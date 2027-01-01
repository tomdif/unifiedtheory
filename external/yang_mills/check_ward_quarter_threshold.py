"""Exact lower sum in the quarter-threshold test for the physical Ward identity."""

from fractions import Fraction
from math import factorial, isqrt


def sqrt_upper(value, scale):
    scaled_square = value * scale**2
    root = isqrt(scaled_square.numerator // scaled_square.denominator)
    return Fraction(root + 1, scale)


def atan_reciprocal_sum(denominator, terms):
    return sum(Fraction((-1)**j, (2*j+1) * denominator**(2*j+1)) for j in range(terms))


def certified_lower_sum(mass, subdivisions, endpoint, series_terms, pi_upper, root_scale):
    # Machin's identity and the alternating arctangent series bound pi from above.
    assert 16 * atan_reciprocal_sum(5, 7) - 4 * atan_reciprocal_sum(239, 2) < pi_upper
    coefficients = [Fraction(1, factorial(2*j+1)) for j in range(series_terms)]
    first_omitted = Fraction(1, factorial(2*series_terms+1))
    tail_ratio = Fraction(endpoint**2, (2*series_terms+2) * (2*series_terms+3))
    assert tail_ratio < 1
    rounding_scale = 10**8
    total = 0
    for i in range(1, endpoint * subdivisions + 1):
        u = Fraction(i, subdivisions)
        u_squared = u**2
        root = sqrt_upper((pi_upper * mass) ** 2 + u_squared, root_scale)
        sinh_over_u = first_omitted / (1-tail_ratio)
        for coefficient in reversed(coefficients):
            sinh_over_u = coefficient + u_squared * sinh_over_u
        denominator = sinh_over_u**2 * pi_upper * (pi_upper * mass + root)
        lower_integrand = 1 / denominator
        total += lower_integrand * rounding_scale // 1
    return Fraction(total, subdivisions * rounding_scale)


if __name__ == "__main__":
    for mass, params in [
        (Fraction(1, 4), (64, 5, 9, Fraction(22, 7), 10**6)),
        (Fraction(158, 625), (2048, 8, 15, Fraction(355, 113), 10**8)),
    ]:
        lower_bound = certified_lower_sum(mass, *params)
        assert lower_bound > mass
        print(f"Integral lower bound {lower_bound} exceeds {mass}.")
