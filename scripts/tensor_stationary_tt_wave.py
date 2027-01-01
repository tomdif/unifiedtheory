"""Test the transverse metric ripple using real-space oscillators and pair states."""

from math import asinh, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre


def check_oscillators():
    n, mass, spacing = 5, 1.3, 0.64
    volume = (n * spacing) ** 3
    points = np.indices((n, n, n))
    labels = np.arange(n**3).reshape((n,) * 3)
    identity = np.eye(n**3)
    differences = [
        (identity[np.roll(labels, -1, axis=axis).ravel()] - identity) / spacing
        for axis in range(3)
    ]
    dx, dy, dz = differences
    ripple = sqrt(2) * np.cos(2 * pi * points[2].ravel() / n)

    def stiffness(strain):
        return (mass**2 * identity + dz.T @ dz
                + dx.T @ (np.exp(-2 * strain * ripple)[:, None] * dx)
                + dy.T @ (np.exp(2 * strain * ripple)[:, None] * dy))

    step = 2e-5
    vertex = (stiffness(step) - stiffness(-step)) / (2 * step)
    values, modes = np.linalg.eigh(stiffness(0))
    omega = np.sqrt(values)
    transformed = modes.T @ vertex @ modes
    energy_sum = omega[:, None] + omega[None, :]
    direct = np.sum(transformed**2 / (np.outer(omega, omega) * energy_sum**3)) / (4 * volume)

    wave_squared = (2 * np.sin(pi * points / n) / spacing) ** 2
    energy = np.sqrt(mass**2 + wave_squared.sum(axis=0))
    shifted = np.roll(energy, -1, axis=2)
    momentum = np.sum((wave_squared[0] - wave_squared[1])**2
                      / (energy * shifted * (energy + shifted)**3)) / volume
    np.testing.assert_allclose(direct, momentum, rtol=2e-9)
    print(f"One real scalar, finite lattice: real space {direct:.10g}, momentum pairs {momentum:.10g}")


def three_scalar_submass_ratio(mass_squared, wave_number):
    half_transfer = abs(wave_number) / (2 * sqrt(mass_squared))
    if half_transfer >= 1:
        return 0.0
    nodes, weights = roots_legendre(48)
    cosine = ((1 + nodes) / 2)[:, None]
    radius_max = np.sqrt(1 - half_transfer**2 * (1 - cosine**2)) - half_transfer * cosine
    radius = radius_max * ((1 + nodes) / 2)[None, :]
    center = 1 + radius**2 + half_transfer**2
    split = 2 * half_transfer * radius * cosine
    plus, minus = np.sqrt(center + split), np.sqrt(center - split)
    radial_measure = radius**6 * (1 - cosine**2)**2
    integral = np.sum(np.outer(weights, weights) * radius_max / 4
                      * radial_measure / (plus * minus * (plus + minus)**3))
    return 3 * integral / (4 * pi**2)


def main():
    check_oscillators()
    limit = (19 / (6 * sqrt(2)) - 2.5 * asinh(1)) / (20 * pi**2)
    radial = quad(lambda u: u**6 / (1 + u**2)**2.5, 0, 1)[0] / (20 * pi**2)
    np.testing.assert_allclose(radial, limit, rtol=2e-14)
    for mass_squared in (1e2, 1e4, 1e6, 1e10):
        ratio = three_scalar_submass_ratio(mass_squared, 1.0)
        print(f"X={mass_squared:g}, submass TT inertia / X = {ratio:.12g}")
    np.testing.assert_allclose(ratio, limit, rtol=2e-5)
    print(f"Analytic submass coefficient = {limit:.12g}")


if __name__ == "__main__":
    main()
