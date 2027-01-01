"""Numerical checks for the fixed-heat comparison on explicit spectral laws."""

from itertools import combinations
from math import cos, erfc, exp, isclose, log, log1p, pi, sin, sinh, sqrt
from random import Random


def shell_grid(size, squared_mass, time, sigma):
    """Midpoints in sqrt(z) remove the Jacobian singularity at z=0."""
    for i in range(size):
        z = ((i + 0.5) / size) ** 2
        exponent = -(time**2 / (4 * sigma)) * (1 - z) / z
        exponent -= sigma * squared_mass * z / (1 - z)
        yield z, exponent


def shell_response(x, time=1.25, sigma=0.7, momentum=1.3):
    grid = list(shell_grid(6000, x, time, sigma))
    total = sum(exp(v) for _, v in grid)
    shifted = sum(exp(v - sigma * momentum**2 * z) for z, v in grid)
    return (2 / (sigma * len(grid))) * total, shifted / total


def positive_definite(matrix):
    size = len(matrix)
    factor = [[0.0] * size for _ in range(size)]
    for i in range(size):
        for j in range(i + 1):
            residual = matrix[i][j] - sum(factor[i][k] * factor[j][k] for k in range(j))
            if i == j:
                if residual <= 0:
                    return False
                factor[i][j] = sqrt(residual)
            else:
                factor[i][j] = residual / factor[j][j]
    return True


def smallest_ratio(powers, ordinary, modulated):
    lo, hi = 0.0, 1.0
    for _ in range(52):
        mid = (lo + hi) / 2
        matrix = [
            [modulated[i + j] - mid * ordinary[i + j] for j in powers]
            for i in powers
        ]
        if positive_definite(matrix):
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def check_signed_filters():
    sigma, time = 0.7, 1.25
    integral, massless = shell_response(0, time, sigma)
    c = time**2 / (4 * sigma)
    exact = (2 / sigma) * (1 - sqrt(pi * c) * exp(c) * erfc(sqrt(c)))
    assert isclose(integral, exact, abs_tol=8e-9)
    # A finite positive law to exercise both Gram matrices; these are model data.
    masses = [(j + 1) / 32 for j in range(64)]
    responses = [shell_response(x, time, sigma) for x in masses]
    weights, ratios = zip(*responses)
    assert all(u < v for u, v in zip((massless,) + ratios, ratios))
    ordinary = [sum(w * x**j for w, x in zip(weights, masses)) for j in range(25)]
    modulated = [
        sum(w * r * x**j for w, r, x in zip(weights, ratios, masses))
        for j in range(25)
    ]
    minima = [smallest_ratio(range(k + 1), ordinary, modulated) for k in range(3)]
    assert minima[0] > minima[1] > minima[2] > massless
    for k, minimum in enumerate(minima):
        for powers in combinations(range(7), k + 1):
            assert smallest_ratio(powers, ordinary, modulated) >= minimum - 1e-9

    rng = Random(731)
    for k, minimum in enumerate(minima):
        for _ in range(100):
            switches = set(rng.sample(range(1, 13), k))
            sign = 1
            coefficients = []
            for j in range(13):
                if j in switches:
                    sign *= -1
                coefficients.append(sign * rng.uniform(0.1, 2))
            values = [sum(v * x**j for j, v in enumerate(coefficients)) for x in masses]
            weight = [w * v**2 for v, w in zip(values, weights)]
            assert sum(w * r for w, r in zip(weight, ratios)) >= minimum * sum(weight) - 1e-10
    print("Gaussian kernel and bounded-sign model minima:", massless, minima)


def log_moment(n, x, time, sigma=1, endpoint_power=0):
    grid = [
        n * log(z) + value + endpoint_power * log1p(-z)
        for z, value in shell_grid(80000, x, time, sigma)
    ]
    biggest = max(grid)
    return biggest + log(sum(exp(y - biggest) for y in grid) * 2 / (len(grid) * sigma))


def check_two_time_limit():
    # For one positive-mass shell the predicted limit is its mass.
    n = 10000
    t1, t2 = 1.0, 2.0
    def deficit(x):
        return 4 * sqrt(n) * (log_moment(n, x, t1) - log_moment(n, x, t2)) / (t2**2 - t1**2)
    massive, massless = deficit(0.64), deficit(0.0)
    assert abs(massive - 0.8) < 0.025
    assert 0.008 < massless < 0.013
    print("Two-time inferred masses at n=10000 for masses 0 and 0.8:", massless, massive)

    # With sigma=1 and rho(dx)=x exp(-x) dx, L(z/(1-z))=(1-z)^2.
    # The predicted n-times-deficit coefficient is three times the shell value.
    n = 1000
    first = log_moment(n, 0, t1, endpoint_power=2)
    second = log_moment(n, 0, t2, endpoint_power=2)
    coefficient = 4 * n * (first - second) / (t2**2 - t1**2)
    assert abs(coefficient - 3) < 0.02
    print("Gapless continuous law gives normalized 1/n coefficient:", coefficient)


def check_matsubara_identity():
    n, period = 16, 2.0
    a = period / n
    energies = [0, 0.63, 1.9]
    entries = [[1, 0.8, 0.12], [0.8, -0.25, 0.43], [0.12, 0.43, -0.07]]
    raw = [exp(-period * e) for e in energies]
    probability = [v / sum(raw) for v in raw]
    mean = sum(p * entries[i][i] for i, p in enumerate(probability))
    def correlation(d):
        return sum(
            probability[i] * exp(-a * d * (f - e)) * entries[i][j]**2
            for i, e in enumerate(energies) for j, f in enumerate(energies)
        ) - mean**2
    for mode in range(1, n // 2):
        freq = (2 * sin(pi * mode / n) / a) ** 2
        direct = a * sum(cos(2 * pi * mode * d / n) * correlation(d) for d in range(n))
        paired = 0.0
        for i, e in enumerate(energies):
            for j in range(i + 1, len(energies)):
                gap = energies[j] - e
                dispersion = (2 * sinh(a * gap / 2) / a) ** 2
                numerator = (1 - exp(-period * gap)) * 2 * sinh(a * gap) / a
                paired += probability[i] * entries[i][j]**2 * numerator / (dispersion + freq)
        assert isclose(direct, paired, rel_tol=1e-10, abs_tol=1e-13)
    print("Finite thermal transform checked at all seven nonzero non-Nyquist modes.")


if __name__ == "__main__":
    check_signed_filters()
    check_two_time_limit()
    check_matsubara_identity()
