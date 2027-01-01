#!/usr/bin/env python3
"""Check the orthogonal-translate calibration and the two momentum orientations."""

from itertools import product
from math import exp, hypot, pi, sqrt

import numpy as np


def check_gram_calibration(rng):
    points = rng.uniform(-8, 8, (256, 3))
    signs = np.array(list(product((-1, 1), repeat=3)))
    corners = np.array(list(product((0, 1), repeat=3)))
    a = pi / 2
    mass_values = (0, 0.015, 0.5, 1, 3, 10)
    for mass in mass_values:
        target = exp(-hypot(a, mass))
        slope = a / hypot(a, mass)
        energy = np.hypot(np.linalg.norm(points, axis=1), mass)
        shifted = np.cos(sqrt(3) * points).mean(axis=1)
        witness = np.exp(-energy) * (1 - slope * shifted)
        assert witness.max() <= target + 1e-14
        phase = np.exp(1j * a * signs @ corners.T)
        gram = target * (phase.conj().T @ phase) / len(signs)
        assert np.linalg.norm(gram - target * np.eye(8)) < 2e-14
        # Tight mixtures of two disjoint nearby shells make the axial entry zero.
        eta = 0.001
        heat = np.array([exp(-hypot(a - eta, mass)), exp(-hypot(a + eta, mass))])
        off_diagonal = heat * np.cos([a - eta, a + eta])
        w = -off_diagonal[1] / (off_diagonal[0] - off_diagonal[1])
        weights = np.array([w, 1 - w])
        assert min(weights) > 0 and abs(weights @ off_diagonal) < 1e-14
        assert target - 2e-6 <= weights @ heat <= target + 1e-14
    return len(points) * len(mass_values)


def check_periodic_alignment(rng):
    checks = 0
    for side in (3, 4, 5):
        sites = np.array(list(product(range(side), repeat=3)))
        theta = sites * (2 * pi / side)
        differences = theta[:, None] - theta
        kinetic = (2 - 2 * np.cos(differences)).sum(axis=2)
        single = (2 - 2 * np.cos(theta)).sum(axis=1)
        columns = rng.normal(size=(len(sites), 4)) + 1j * rng.normal(size=(len(sites), 4))
        positive = columns @ columns.conj().T
        weights = abs(positive) ** 2
        for s in (0.1, 0.85, 2, 8):
            attenuated = np.exp(-s * kinetic) * weights
            relative = (kinetic * attenuated).sum() / attenuated.sum()
            return_weights = np.exp(-s * single)
            sharp = (single @ return_weights) / return_weights.sum()
            assert relative <= sharp + 1e-12
            assert sharp <= 3 / s
            uniform = np.exp(-s * kinetic)
            assert abs((kinetic * uniform).sum() / uniform.sum() - sharp) < 1e-12
            checks += 1
    return checks


if __name__ == "__main__":
    generator = np.random.default_rng(518037)
    print(f"{check_gram_calibration(generator)} cone multiplier checks and six sharp eight-corner Grams passed")
    print(f"{check_periodic_alignment(generator)} finite-torus positive-operator checks passed")
