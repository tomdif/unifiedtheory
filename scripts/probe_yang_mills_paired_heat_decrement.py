#!/usr/bin/env python3
"""Exact paired Wilson transfer algebra and the time-difference primitive bound."""

from fractions import Fraction as Q
from math import gcd


EIGENVALUES = (Q(1), Q(3, 4), Q(3, 4), Q(2, 9))
PRIMITIVE = ((1, 4, 3, -2), (2, 3, 7, 6), (1, -3, 9, 0), (-4, 1, 2, 7))


def check_pair(near, imbalance, step):
    far = near + imbalance
    common = gcd(step, imbalance - step)
    left_count = step // common
    right_count = (imbalance - step) // common
    direct = squares = paired_weight = 0
    for i, x in enumerate(EIGENVALUES):
        for j, y in enumerate(EIGENVALUES):
            coefficient = PRIMITIVE[i][j]
            for orientation in (coefficient, PRIMITIVE[j][i]):
                direct += orientation**2 * (
                    (x**near * y**far)**2 - (x**(near + step) * y**(far - step))**2
                )
            buffered = (x * y)**near * coefficient
            for p in range(left_count):
                for q in range(right_count):
                    prefix = common * (left_count + right_count - 2 - p - q)
                    suffix = common * (p + q)
                    commutator = x**(2 * common) - y**(2 * common)
                    squares += (x**prefix * buffered * commutator * y**suffix)**2
            ratio = min(x, y) / max(x, y)
            frequency_filter = (1 - ratio**(2 * step)) * (1 - ratio**(2 * (imbalance - step)))
            frequency_filter /= 1 + ratio**(2 * imbalance)
            paired_weight += buffered**2 * (x**(2 * imbalance) + y**(2 * imbalance)) * frequency_filter
    assert direct == squares == paired_weight > 0


def check_primitive(near, far, step, shift, order):
    mass = norm = reversed_norm = positive = positive_moment = 0
    decrement = reversed_loss = 0
    for i, x in enumerate(EIGENVALUES):
        for j, y in enumerate(EIGENVALUES):
            primitive = x**near * y**far * PRIMITIVE[i][j]
            reversed_primitive = x**near * y**far * PRIMITIVE[j][i]
            mass += primitive**2
            reversed_norm += reversed_primitive**2
            ratio = x / y
            difference = 1 - ratio**shift
            weight = difference**(2 * order) * primitive**2
            loss = (1 - ratio**(2 * step)) * weight
            norm += weight
            decrement += loss
            if x < y:
                positive += weight
                positive_moment += difference * weight
            elif x > y:
                reversed_loss -= loss

    # The rational lower bound e > 8/3 slightly enlarges both analytic errors.
    imbalance = far - near
    lower_e = Q(8, 3)
    power = 2 * order
    eps_zero = reversed_norm * (order * shift / (lower_e * (imbalance - order * shift)))**power
    eps_one = 4 * step * shift**power * reversed_norm * (
        (power + 1) / (2 * lower_e * (imbalance - step - order * shift))
    )**(power + 1)
    assert norm - positive <= eps_zero and reversed_loss <= eps_one
    assert positive_moment**power * mass >= positive**(power + 1)
    fraction = min(Q(1), Q(2 * step, shift))
    assert decrement + reversed_loss >= fraction * positive_moment
    assert decrement + eps_one >= 0
    lower_weight = max(0, norm - eps_zero)
    assert (decrement + eps_one)**power * mass >= fraction**power * lower_weight**(power + 1)
    return lower_weight > 0


if __name__ == "__main__":
    pair_cases = primitive_cases = positive_lower_bounds = 0
    for near in (1, 2):
        for imbalance in range(2, 12):
            for step in range(1, imbalance):
                check_pair(near, imbalance, step)
                pair_cases += 1
        for far in (13, 19):
            for step in (1, 2):
                for shift in (1, 3):
                    for order in (1, 2):
                        positive_lower_bounds += check_primitive(near, far, step, shift, order)
                        primitive_cases += 1
    assert positive_lower_bounds > 0
    print(f"PASS: {pair_cases} exact positive decompositions and paired frequency filters")
    print(f"PASS: {primitive_cases} exact primitive checks, {positive_lower_bounds} positive retained weights")
