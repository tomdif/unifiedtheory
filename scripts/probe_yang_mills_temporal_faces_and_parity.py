"""Finite checks of the temporal-face and electric-parity calculations."""

from collections import Counter
from itertools import combinations, product
from math import asinh, cos, exp, pi, sin, sqrt


def slab_coefficients(radius):
    # Integrate the positive-octant Fourier multipliers in q = radius*p.
    # Cubic symmetry replaces D1+D2 in the integral by 2W/3.
    count = 68
    step = min(pi * radius, 22.0) / count
    levels = [4 * sin((i + 0.5) * step / (2 * radius)) ** 2 for i in range(count)]
    one_wall = both_walls = 0.0
    for level_a in levels:
        for level_b in levels:
            pair = level_a + level_b
            for level_c in levels:
                w = pair + level_c
                spectral_weight = (2 / 3) * sqrt(w / (w + 4))
                propagation = exp(-4 * radius * asinh(sqrt(w) / 2))
                one_wall += spectral_weight * propagation
                both_walls += spectral_weight * 2 * propagation / (1 + propagation)
    factor = 16 * radius * step**3 / pi**3
    return factor * one_wall, factor * both_walls


def check_slab():
    expected = (1 / pi**2, 7 * pi**2 / 360)
    errors = []
    for r in (4, 8, 16, 32):
        values = slab_coefficients(r)
        errors.append(max(abs(value / target - 1) for value, target in zip(values, expected)))
        print(f"r={r:2}  scaled one-wall and two-wall variances {values[0]:.8f}, {values[1]:.8f}")
    assert errors[-1] < 0.002 and errors[-1] < errors[0]
    eta4 = (7 / 8) * pi**4 / 90
    eta8 = (127 / 128) * pi**8 / 9450
    fraction = eta8 / (2 * eta4**2)
    assert abs(fraction - 0.5553935860) < 1e-9
    print(f"Best additive fraction of joint variance {fraction:.8f}")


def check_finite_period_regression():
    # Enumerate the whole time circle of a small, positive, symmetric transfer.
    kernel = ((1.2, 0.7), (0.7, 0.9))
    paths = []
    n = 8
    for path in product(range(2), repeat=n):
        weight = 1.0
        for j, state in enumerate(path):
            weight *= kernel[state][path[(j + 1) % n]]
        paths.append((path, weight))
    z = sum(weight for _, weight in paths)
    mean = sum(weight * path[0] for path, weight in paths) / z
    side = [0.0, 0.0]
    f = [0.0, 0.0]
    trans = [[0.0, 0.0], [0.0, 0.0]]
    for path, weight in paths:
        left, right = path[-1], path[1]
        side[left] += weight / z
        f[left] += weight * (path[0] - mean) / z
        trans[left][right] += weight / z
    for i in range(2):
        f[i] /= side[i]
        trans[i] = [entry / side[i] for entry in trans[i]]
    a, b = 1 + trans[0][0], trans[0][1]
    c, d = trans[1][0], 1 + trans[1][1]
    det = a * d - b * c
    h = [(d * f[0] - b * f[1]) / det, (a * f[1] - c * f[0]) / det]
    norm = sum(weight * (h[path[-1]] + h[path[1]]) ** 2 for path, weight in paths) / z
    analytic = 2 * sum(s * x * y for s, x, y in zip(side, f, h))
    assert abs(norm - analytic) < 1e-12
    for time, state in product((-1, 1), range(2)):
        residual = sum(
            weight * (path[0] - mean - h[path[-1]] - h[path[1]])
            for path, weight in paths if path[time] == state
        )
        assert abs(residual) / z < 1e-12
    print("Finite-period additive normal equations agree with exhaustive conditional regression")


def check_prisms():
    n, period = 4, 8
    def unit(direction):
        return tuple(int(i == direction) for i in range(3))

    def shift(site, step):
        return tuple((x + y) % n for x, y in zip(site, step))

    # Mark all possible even-time midfaces to test the maximal incidence.
    incidence = Counter()
    for t, site, (i, j) in product(range(0, period, 2), product(range(n), repeat=3), combinations(range(3), 2)):
        for end in ((t - 1) % period, (t + 1) % period):
            incidence[("spatial", end, site, i, j)] += 1
        edges = ((site, i), (shift(site, unit(j)), i), (site, j), (shift(site, unit(i)), j))
        for tick in ((t - 1) % period, t):
            for base, direction in edges:
                incidence[("temporal", tick, base, direction)] += 1
    for axis, expected in (("spatial", 2), ("temporal", 4)):
        assert {count for key, count in incidence.items() if key[0] == axis} == {expected}

    # All possible one-step signed seam patterns on the four boundary edges.
    for signs in product((-1, 1), repeat=4):
        boundary = signs.count(-1) % 2
        outer = (*signs, 1, 1, 1, 1, 1, 1)
        assert outer.count(-1) % 2 == boundary

    kappa = 1 + 2.5 * (1 - cos(pi / 10))
    beta_slope = 11 / (3 * pi**2)
    exponent = 4 * kappa * beta_slope - 1.5
    assert 4 * beta_slope < 1.5 < 4 * (21 / 20) * beta_slope
    assert 0.1678 < exponent < 0.1679 and 6 * beta_slope < 3
    print(f"Prism incidence and sign checks passed, parity norm exponent {exponent:.8f}")


if __name__ == "__main__":
    check_slab()
    check_finite_period_regression()
    check_prisms()
