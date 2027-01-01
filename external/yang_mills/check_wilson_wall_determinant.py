"""Exact rational certificate for the curved-wall determinant in section 8."""

from collections import defaultdict
from fractions import Fraction
from math import comb, isqrt


# Signed images of the three color basis vectors for the three quarter turns.
ROTATIONS = ((1, 3, -2), (-3, 2, 1), (2, -1, 3))
IDENTITY = (1, 2, 3)
ORIGIN = (0, 0, 0)


def compose(rotation, other):
    return tuple((1 if j > 0 else -1) * rotation[abs(j) - 1] for j in other)


def inverse(rotation):
    result = [0] * 3
    for j, image in enumerate(rotation, 1):
        result[abs(image) - 1] = j if image > 0 else -j
    return tuple(result)


def symbol():
    matrix = defaultdict(int)

    def add(row, col, shift, rotation, sign):
        for j, image in enumerate(rotation):
            key = (3 * row + abs(image) - 1, 3 * col + j, shift)
            matrix[key] += sign if image > 0 else -sign

    steps = tuple(tuple(int(k == j) for k in range(3)) for j in range(3))
    for row, (i, j) in enumerate(((1, 2), (2, 0), (0, 1))):
        a, b = ROTATIONS[i], ROTATIONS[j]
        c = compose(compose(a, b), inverse(a))
        add(row, i, ORIGIN, IDENTITY, 1)
        add(row, i, steps[j], c, -1)
        add(row, j, steps[i], a, 1)
        add(row, j, ORIGIN, compose(c, inverse(b)), -1)
    return matrix


def adjoint(matrix):
    return {(j, i, tuple(-x for x in shift)): v
            for (i, j, shift), v in matrix.items()}


def multiply(left, right):
    rows = defaultdict(list)
    for (i, j, shift), v in right.items():
        rows[i].append((j, shift, v))
    result = defaultdict(int)
    for (i, k, shift), u in left.items():
        for j, offset, v in rows[k]:
            total = tuple(x + y for x, y in zip(shift, offset))
            result[i, j, total] += u * v
    return {key: v for key, v in result.items() if v}


def squared_norm(matrix):
    return sum(v * v for v in matrix.values())


def trace_moments():
    derivative = symbol()
    laplacian = multiply(adjoint(derivative), derivative)
    return (9, squared_norm(derivative), squared_norm(laplacian),
            squared_norm(multiply(derivative, laplacian)),
            squared_norm(multiply(laplacian, laplacian)))


POLYNOMIAL = tuple(map(Fraction, ('-.01', '.936', '-.191', '.0197', '-.000752')))


def omega_lower(x):
    ratio = Fraction(x, 4 + x)
    color = Fraction(isqrt(int(10**12 * ratio)), 10**6)
    return 2 * sum(color**(2*k + 1) / (2*k + 1) for k in range(30))


def unit_interval_bernstein(left):
    power = [sum(POLYNOMIAL[j] * comb(j, i) * left**(j-i)
                 for j in range(i, 5)) for i in range(5)]
    return [sum(power[j] * comb(i, j) / comb(4, j) for j in range(i+1))
            for i in range(5)]


def verify():
    values = [omega_lower(i) for i in range(17)]
    for i in range(16):
        for j, coefficient in enumerate(unit_interval_bernstein(i)):
            chord = ((4-j) * values[i] + j * values[i+1]) / 4
            assert chord - coefficient > Fraction(3, 1000)
    moments = trace_moments()
    assert moments == (9, 36, 252, 2022, 17388)
    lower = sum(x*y for x, y in zip(moments, POLYNOMIAL))
    assert lower == Fraction(1528953, 125000)
    # arcosh(4) < 2.065, by exp(2.065) > 4 + sqrt(15).
    term = value = Fraction(1)
    for k in range(1, 11):
        term *= Fraction(2065, 1000*k)
        value += term
    assert value > 4 and (value - 4)**2 > 15
    print(f"moments {moments}; curved lower bound {lower}; flat upper bound 12.09")


if __name__ == "__main__":
    verify()
