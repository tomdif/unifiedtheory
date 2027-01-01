#!/usr/bin/env python3
"""Exact checks of the periodic variance bound and the boundary energy correction."""

from fractions import Fraction
from itertools import product


def solve(matrix, rhs):
    """Solve one positive definite system by exact Gaussian elimination."""
    size = len(rhs)
    rows = [row[:] + [entry] for row, entry in zip(matrix, rhs)]
    for index in range(size):
        pivot = rows[index][index]
        assert pivot > 0
        for other in range(index + 1, size):
            scale = rows[other][index] / pivot
            if scale:
                for column in range(index, size + 1):
                    rows[other][column] -= scale * rows[index][column]
    answer = [Fraction(0)] * size
    for index in reversed(range(size)):
        remainder = sum(rows[index][j] * answer[j] for j in range(index + 1, size))
        answer[index] = (rows[index][-1] - remainder) / rows[index][index]
    return answer


def conditional_covariance(period, influence, walls):
    """Covariance with X_0+X_(period/2), removing prescribed wall coordinates."""
    sites = [site for site in range(period) if site not in walls]
    matrix = []
    for site in sites:
        neighbors = {(site - 1) % period, (site + 1) % period}
        row = [Fraction(other == site) - influence * (other in neighbors) for other in sites]
        matrix.append(row)
    source = [Fraction(site in {0, period // 2}) for site in sites]
    return dict(zip(sites, solve(matrix, source)))


def check_circle(q, half_period):
    period = 2 * half_period
    influence = q / (1 + q**2)
    full = conditional_covariance(period, influence, set())
    variance = full[0] + full[half_period]
    for lag in range(1, half_period):
        paired_covariance = full[lag] + full[lag + half_period]
        ratio = (q**lag + q**(half_period - lag)) / (1 + q**half_period)
        assert paired_covariance == variance * ratio

    cases = 0
    for before in range(1, half_period - 1):
        for after in range(1, half_period - before):
            walls = {site % period for cut in (-before, after) for site in (cut, cut + half_period)}
            local = conditional_covariance(period, influence, walls)
            local_variance = local[0] + local[half_period]
            k = (1 - q**(2 * before)) * (1 - q**(2 * after)) / (1 - q**(2 * (before + after)))
            correction = (1 - q**half_period) / (1 + q**half_period)
            assert local_variance == variance * k * correction
            cases += 1
    return cases


def check_energy_correction(eigenvalue, half_period):
    def kernel(ticks, x, y):
        sign = 1 if x == y else -1
        return (1 + sign * eigenvalue**ticks) / 2

    def partition(ticks):
        return 1 + eigenvalue**ticks

    period = 2 * half_period
    states = range(2)
    pairs = list(product(states, repeat=2))
    vacuum = {pair: Fraction(1, 2) for pair in pairs}
    center = partition(period + 1) / partition(period)
    clock = {
        (x, y): kernel(half_period + 1, x, y) - center * kernel(half_period, x, y)
        for x, y in pairs
    }
    arbitrary = dict(zip(pairs, map(Fraction, [2, -1, 5, 3])))
    for source in (vacuum, clock, arbitrary):
        u = {(x, y): source[x, y] / kernel(half_period, x, y) for x, y in pairs}
        square = sum(entry**2 for entry in source.values())
        overlap = difference = paired_shift = opposite_sign_cost = Fraction(0)
        for x, v, w, y in product(states, repeat=4):
            short = kernel(1, x, v) * kernel(1, w, y)
            contribution = short * source[x, y] * source[v, w]
            overlap += contribution
            if contribution < 0:
                opposite_sign_cost -= 2 * contribution
            diff = (u[x, y] - u[v, w])**2
            difference += short * kernel(half_period, v, w) * kernel(half_period, y, x) * diff / 2
            paired_shift += short * kernel(half_period - 1, v, y) * kernel(half_period - 1, w, x) * diff
        correction = sum(
            source[x, y]**2 * (1 - kernel(half_period + 2, x, y) / kernel(half_period, x, y))
            for x, y in pairs
        )
        assert square - overlap == difference + correction
        assert 0 <= opposite_sign_cost <= square - overlap
        if source is vacuum:
            assert square == overlap and difference > 0 and correction < 0
        if source is clock:
            assert sum(source[x, y] * kernel(half_period, x, y) for x, y in pairs) == 0
            assert paired_shift > 0
            for x, y in pairs:
                assert sum(
                    kernel(1, x, v) * source[v, y] - source[x, v] * kernel(1, v, y)
                    for v in states
                ) == 0
    squared_deviation = sum(
        (kernel(half_period, x, y) - kernel(half_period + 2, x, y))**2 for x, y in pairs
    )
    assert squared_deviation == partition(period) - 2 * partition(period + 2) + partition(period + 4)


if __name__ == "__main__":
    cases = sum(
        check_circle(q, half_period)
        for q in (Fraction(1, 5), Fraction(1, 3), Fraction(9, 25))
        for half_period in (3, 4, 5, 8, 10)
    )
    print(f"PASS: {cases} exact paired two-wall variance ratios across 15 Gaussian circles")
    for eigenvalue in (Fraction(1, 5), Fraction(3, 4)):
        for half_period in (3, 7):
            check_energy_correction(eigenvalue, half_period)
    print("PASS: 12 exact two-state energy corrections, including vacuum cancellation")
