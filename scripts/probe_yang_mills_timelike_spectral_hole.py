#!/usr/bin/env python3
"""Numerical checks of the rotation, mass-hole and gated-source formulas."""

from itertools import product
from math import exp, hypot, pi, sqrt

import numpy as np


def check_singlet_clock():
    radial = np.unique(np.r_[np.linspace(0, 15, 15001), 1.0])
    shell = np.sinc(radial)
    assert np.all(shell >= 1 - radial - 2e-15)
    tetrahedron = np.array([(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]) / sqrt(2)
    distances = np.linalg.norm(tetrahedron[:, None] - tetrahedron, axis=2)
    for mass in (0, 0.02, 0.7, 2, 6):
        energy = np.hypot(radial, mass)
        target = exp(-hypot(1, mass))
        slope = 1 / hypot(1, mass)
        tangent = np.exp(-energy) * (1 - slope * shell)
        assert abs(tangent.max() - target) < 2e-14
        gram = target * np.sinc(distances)
        assert np.linalg.norm(gram - target * np.eye(4)) < 1e-14


def check_free_field_hole():
    # A mass-one free scalar has a one-particle shell and continuum above two.
    trial = 1.5
    time = 0.7
    separation = 1 / trial
    target = exp(-time * trial)
    radii = np.linspace(0, 12, 24001)
    for mass in (0, 1, 2, 2.001, 3, 6, 20):
        if mass == 0:
            energies, momenta = np.array([0]), np.array([0])
        else:
            energies, momenta = np.hypot(mass, radii), radii
        cost = (np.exp(-time * energies) - target) ** 2 + 1 - np.sinc(separation * momenta / pi)
        assert cost.min() > 0.005
    # Positive energy M at nonzero momentum is present on the one-particle shell.
    boosted = sqrt(trial**2 - 1)
    assert abs(np.hypot(1, boosted) - trial) < 1e-14
    assert 1 - np.sinc(separation * boosted / pi) > 0.05
    # A poor choice of distance introduces an alias on this same shell.
    bad_distance = 2 * pi / boosted
    assert abs(1 - np.cos(bad_distance * boosted)) < 1e-14


def check_opposite_momenta():
    for mass, kinetic in product((0, 0.2, 1), (0.1, 0.8, 4)):
        total_mass = 2 * mass + kinetic
        momentum = sqrt((total_mass / 2 - mass) * (total_mass / 2 + mass))
        assert abs(2 * hypot(momentum, mass) - total_mass) < 3e-15


def check_exact_distance():
    # In units of the trial mass, t=1/2 and d=pi/2. Include subthreshold
    # particle masses and the whole rest continuum starting at 2m.
    rng = np.random.default_rng(181126)
    target = exp(-0.5)
    momenta = np.vstack((np.zeros(3), rng.normal(size=(7000, 3)), 4 * np.eye(3)))
    spatial = (1 - np.cos(pi * momenta / 2)).mean(axis=1)
    momentum_squared = (momenta**2).sum(axis=1)
    for first_mass in (0.2, 0.501, 0.6, 0.81, 0.97, 1.0, 1.2, 7):
        rest_masses = [first_mass, 1.16 * first_mass, 1.87 * first_mass, 2 * first_mass]
        if 2 * first_mass <= 1:
            rest_masses.append(1.0)
        rest_masses.extend(np.linspace(2 * first_mass, 2 * first_mass + 5, 17))
        expected = min((exp(-0.5 * m) - target) ** 2 for m in [0, *rest_masses])
        best = (1 - target) ** 2
        for mass in rest_masses:
            energy = np.sqrt(mass**2 + momentum_squared)
            total_cost = (np.exp(-0.5 * energy) - target) ** 2 + spatial
            best = min(best, float(total_cost.min()))
        assert abs(best - expected) < 1e-14


def check_gate_gram():
    # Independent Bernoulli flags at two positions: an exactly solvable
    # projection model for the algebra after the Wilson compression estimate.
    q = 0.41
    flags = list(product((0, 1), repeat=2))
    masses = np.array([q ** sum(f) * (1 - q) ** (2 - sum(f)) for f in flags])
    vacuum = np.sqrt(masses)
    low = np.outer(vacuum, vacuum)
    gate = np.diag([f[0] for f in flags])
    exchange = np.eye(4)[[flags.index((b, a)) for a, b in flags]]
    target = exp(-0.75)
    phase = np.exp(0.43j)
    for physical_heat in (0.27, target, 0.93):
        for uv_heat in (0.0, 1e-6):
            transfer = physical_heat * low + uv_heat * (np.eye(4) - low)
            unit_gated = gate @ vacuum / sqrt(q)
            cost = np.linalg.norm(transfer @ unit_gated - target * unit_gated) ** 2
            cost += np.linalg.norm(unit_gated - phase * exchange @ unit_gated) ** 2 / 2
            incoming_cost = (physical_heat - target) ** 2 + 1 - phase.real
            predicted = q * incoming_cost + (1 - q) * (1 + target**2)
            assert abs(cost - predicted) <= 2 * uv_heat + 1e-14
    for count in (1, 2, 5, 8):
        patterns = np.array(list(product((0, 1), repeat=count)))
        accepted = patterns.sum(axis=1)
        weights = q**accepted * (1 - q)**(count - accepted)
        mean_square = weights @ (accepted / (count * q) - 1)**2
        assert abs(mean_square - (1 - q) / (count * q)) < 1e-14


if __name__ == "__main__":
    check_singlet_clock()
    check_free_field_hole()
    check_opposite_momenta()
    check_exact_distance()
    check_gate_gram()
    print("Singlet clock, tetrahedral Gram, mass holes, aliases, rest sums, exact distance and gate offset passed.")
