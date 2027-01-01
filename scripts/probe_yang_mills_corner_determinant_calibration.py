#!/usr/bin/env python3
"""Rational certificate for the eight-corner signed determinant at zero mass."""

from fractions import Fraction as Q
from math import factorial, prod


SPINS = (1, 3, 3, 1)
DUAL = tuple(Q(number, 1_000_000) for number in (1_000_000, 3_377_086, 5_695_154, 9_604_366))
SERIES_ERROR = Q(4) ** 29 / factorial(29)


def rounded(value):
    return Q(round(value * 10**14), 10**14)


def exponential_and_trig(x):
    """Degree-28 polynomials with rounded absolute error below 1e-13 on [0,4]."""
    term = Q(1)
    exponential = cosine = term
    sine = Q(0)
    for degree in range(1, 29):
        term *= x / degree
        exponential += (-1) ** degree * term
        if degree % 2 == 0:
            cosine += (-1) ** (degree // 2) * term
        else:
            sine += (-1) ** ((degree-1) // 2) * term
    return rounded(exponential), rounded(cosine), rounded(sine)


def diagonal_score(heat, cosine):
    return heat * sum(
        b * count * (1 + cosine) ** (3-j) * (1-cosine) ** j
        for j, (b, count) in enumerate(zip(DUAL, SPINS))
    )


def second_derivative(heat, cosine, sine):
    u = 1-cosine
    terms = list(DUAL)
    polynomials = []
    for n in (3, 2, 1):
        polynomial = sum(
            Q(factorial(3), factorial(n)) * Q(factorial(n), factorial(j)*factorial(n-j))
            * value * (2-u)**(n-j) * u**j for j, value in enumerate(terms)
        )
        polynomials.append(polynomial)
        terms = [right-left for left, right in zip(terms, terms[1:])]
    p, first, second = polynomials
    return heat * (p + (cosine-2*sine)*first + sine*sine*second)


def check_exact_design():
    left, right = Q(13124189, 10**7), Q(13124190, 10**7)
    tol = Q(1, 10**13)
    ends = [exponential_and_trig(x) for x in (left, right)]
    def critical(heat, cosine, sine):
        return 3+21*cosine-7*sine-3*heat*(1+cosine)**3
    assert critical(*ends[0]) > 10**4*tol and critical(*ends[1]) < -10**4*tol
    low_heat, low_cosine = (value-tol for value in ends[1][:2])
    high_heat, high_cosine = (value+tol for value in ends[0][:2])
    low_B = low_heat * (1+low_cosine)**3
    high_B = high_heat * (1+high_cosine)**3
    low_mix = 7/(8-low_B)
    high_mix = 7/(8-high_B)
    assert Q(9,10) < low_mix <= high_mix < 1
    for j in (1,2,3):
        low = 1/(high_mix*high_heat*(1+high_cosine)**(3-j)*(1-low_cosine)**j)
        high = 1/(low_mix*low_heat*(1+low_cosine)**(3-j)*(1-high_cosine)**j)
        assert DUAL[j]-Q(1,10000) < low <= high < DUAL[j]+Q(1,10000)


def atan_machin_term(d):
    return sum(Q((-1)**k, (2*k+1)*d**(2*k+1)) for k in range(11))


def main():
    # Bounds for angular pair equalization and for the scalar second derivative.
    for offset in (0, 1):
        p, q, r = DUAL[offset:offset+3]
        first = 4 * (q-p)
        second = 2 * (r-2*q+p)
        assert min(first, first + 5*second) > 1
    differences = [y-x for x, y in zip(DUAL, DUAL[1:])]
    assert max(DUAL) < 10 and max(map(abs, differences)) < 4
    assert max(abs(y-x) for x, y in zip(differences, differences[1:])) < 2
    assert SERIES_ERROR + Q(1, 2*10**14) < Q(1, 10**13)
    check_exact_design()
    # The value error from approximating trigonometric functions is below 1e-9.
    nodes = [exponential_and_trig(Q(i, 1000)) for i in range(3144)]
    scores = [diagonal_score(heat, cosine) for heat, cosine, _ in nodes]
    node_max = max(scores)
    assert node_max + Q(1, 10**9) < Q(8_000_001, 1_000_000)
    assert max(scores[20:1201] + scores[1450:]) + Q(1,10**9) < Q(799,100)
    assert max(second_derivative(*node) for node in nodes[1200:1451]) + Q(1,10**8) < -3
    # Linear interpolation error <= 250 h^2/8 from the absolute second derivative.
    score_upper = Q(8_000_001, 1_000_000) + Q(250, 8_000_000)
    upper = (score_upper / 8) ** 8 / prod(b**d for b, d in zip(DUAL, SPINS))

    # Primal law: near-rest packet plus a diagonal packet at x=1.31242.
    weight = Q(625792, 10_000_000)
    heat, cosine, _ = exponential_and_trig(Q(131242, 100000))
    tol = Q(1, 10**13)
    primal = [
        (8*weight if j == 0 else 0)
        + (1-weight)*(heat-tol)*(1+cosine-tol)**(3-j)*(1-cosine-tol)**j
        for j in range(4)
    ]
    lower = prod(value**d for value, d in zip(primal, SPINS))

    machin = 16*atan_machin_term(5) - 4*atan_machin_term(239)
    pi_err = Q(16, 23*5**23) + Q(4, 23*239**23)
    pi_lo, pi_hi = Q(31415926, 10**7), Q(31415927, 10**7)
    assert pi_lo < machin-pi_err and machin+pi_err < pi_hi
    base_lo, _, _ = exponential_and_trig(pi_hi/4)
    base_hi, _, _ = exponential_and_trig(pi_lo/4)
    ratio_lo = lower / (base_hi+tol)**16
    ratio_hi = upper / (base_lo-tol)**16
    assert Q(419656,100000) < ratio_lo < ratio_hi < Q(419673,100000)
    print("Signed eight-corner determinant at zero mass, divided by exp(-4*pi)")
    print("Certified interval: (4.19656, 4.19673)")
    print("Global optimality certificate for the root in (1.3124189, 1.3124190) passed")


if __name__ == "__main__":
    main()
