#!/usr/bin/env python3
"""Check the signed exterior filters for a spatial momentum band."""

from collections import Counter
from fractions import Fraction
from math import comb, cos, exp, hypot, log, pi, sqrt

import numpy as np


def check_finite_stencils():
    checks = 0
    for n in range(1, 17):
        central = comb(2 * n, n)
        weights = [
            Fraction((-1) ** (j + 1) * comb(2 * n, n + j), central)
            for j in range(1, n + 1)
        ]
        assert 2 * sum(weights) == 1
        assert 2 * sum(map(abs, weights)) == Fraction(4**n, central) - 1
        for numerator in range(-12, 13):
            cosine = Fraction(numerator, 12)
            last, current = 1, cosine
            multiplier = Fraction()
            for weight in weights:
                multiplier += 2 * weight * current
                last, current = current, 2 * cosine * current - last
            assert multiplier == 1 - (2 - 2 * cosine) ** n / central
            checks += 1
    return checks


def fejer(sites, order):
    characters = np.exp(2j * pi * np.outer(np.arange(sites), np.arange(order)) / sites)
    return abs(characters.sum(axis=1)) ** 2 / (sites * order)


def check_torus(sites, bandwidth, distance):
    indices = np.arange(sites)
    forbidden = indices[np.minimum(indices, sites - indices) < distance]
    allowed = np.setdiff1d(indices, forbidden)
    assert 4 * bandwidth < sites
    assert 5 * bandwidth * len(forbidden) / sites <= 0.5

    kernel = 2 * fejer(sites, 2 * bandwidth) - fejer(sites, bandwidth)
    inside = kernel[(forbidden[:, None] - forbidden) % sites]
    outside = kernel[(forbidden[:, None] - allowed) % sites]
    rows = np.linalg.solve(np.eye(len(forbidden)) - inside, outside)
    assert np.max(np.sum(abs(rows), axis=1)) <= 6

    residual = kernel - (np.roll(kernel, distance) + np.roll(kernel, -distance)) / 2
    weights = np.zeros(sites)
    weights[distance] = weights[-distance] = 0.5
    weights[allowed] += residual[allowed] + residual[forbidden] @ rows
    error = max(abs(np.fft.fft(weights)[j] - 1) for j in range(-bandwidth, bandwidth + 1))
    assert np.all(weights[forbidden] == 0)
    assert error < 2e-12
    norm = sum(abs(weights))
    # Six times the second-difference bound obtained by differentiating the kernels.
    assert norm <= 1 + 108 * (2 * pi * bandwidth * distance / sites) ** 2 + 1e-12
    return norm, error


def check_cubic_clock():
    # Here the physical clock is one and the displacement is sqrt(3).
    momenta = np.random.default_rng(2041).uniform(-9, 9, (512, 3))
    momenta = np.vstack([momenta, np.ones(3) * pi / (2 * sqrt(3))])
    benchmark = exp(-pi / 2)
    checks = 0
    for mass in (0, 0.1, 0.5, 2, 8):
        for momentum in momenta:
            phase = sqrt(3) * momentum
            folded = (phase + pi) % (2 * pi) - pi
            x = np.linalg.norm(folded) / sqrt(3)
            value = exp(-hypot(mass, np.linalg.norm(momentum))) * np.mean(1 - np.cos(phase))
            bound = (1 - cos(x)) * exp(-hypot(mass, x))
            assert value <= bound + 2e-14
            assert bound <= benchmark + 2e-14
            checks += 1
        diagonal = exp(-hypot(pi / 2, mass))
        assert abs(value - diagonal) < 2e-14
        ratio = diagonal / benchmark
        assert abs((pi / 2 + log(1 / ratio)) ** 2 - (pi / 2) ** 2 - mass**2) < 2e-13
    return checks


def check_signed_walk():
    steps = 8
    cosine = (Fraction(3, 5), Fraction(-5, 13), Fraction(7, 25))
    harmonics = []
    for value in cosine:
        row = [1, value]
        for _ in range(2, steps + 1):
            row.append(2 * value * row[-1] - row[-2])
        harmonics.append(row)
    counts = Counter({(0, 0, 0): 1})
    for step in range(1, steps + 1):
        moved = Counter()
        for site, count in counts.items():
            moved[site] += 6 * count
            for axis in range(3):
                for direction in (-1, 1):
                    neighbor = list(site)
                    neighbor[axis] += direction
                    moved[tuple(neighbor)] += count
        counts = moved
        # Independent sign-reflection symmetry cancels terms containing sines.
        multiplier = Fraction()
        for (x, y, z), count in counts.items():
            sign = 1 if (x + y + z) % 2 == 0 else -1
            phase = harmonics[0][abs(x)] * harmonics[1][abs(y)] * harmonics[2][abs(z)]
            multiplier += count * sign * phase
        assert multiplier / 12**step == ((1 - sum(cosine) / 3) / 2) ** step
    return steps


if __name__ == "__main__":
    print(f"{check_finite_stencils()} exact Laurent multiplier checks passed")
    for sites, bandwidth, distance in ((257, 1, 2), (509, 2, 6), (1021, 4, 6), (2048, 3, 16)):
        norm, error = check_torus(sites, bandwidth, distance)
        print(f"N={sites} k={bandwidth} b={distance}  norm={norm:.8f}  max band error={error:.2g}")
    print(f"{check_cubic_clock()} cubic heat-clock multiplier checks passed")
    print(f"{check_signed_walk()} exact signed-walk convolution checks passed")
