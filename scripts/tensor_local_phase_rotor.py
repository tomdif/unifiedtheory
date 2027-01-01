"""Finite laboratory clock and Hubbard fiber checks for two local wave channels."""

import itertools
import math

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh
import sympy as sp


def tensor_intensity_loop():
    # Exact coordinate-representation operators on a three-site, two-polarization stencil.
    coordinates = [sp.symbols(f'q{x}a q{x}b') for x in range(3)]
    x, y = coordinates[1]
    intensity = x**2 + y**2
    spring, inertia = 3, 2
    def row(site, f):
        u, v = coordinates[site]
        u1, v1 = coordinates[site + 1]
        def momentum(g):
            return (site - 1) * g + 2 * sp.I * (u * sp.diff(g, v) - v * sp.diff(g, u))
        return sp.expand((-sp.diff(f, u, 2) - sp.diff(f, v, 2) +
                          spring * ((u1 - u)**2 + (v1 - v)**2) * f +
                          momentum(momentum(f)) / inertia) / 2)
    def loop(f):
        return sp.expand(row(0, row(1, f)) - row(1, row(0, f)))
    expected = 2 * spring * (x * (x - coordinates[0][0]) + y * (y - coordinates[0][1]))
    test = x * coordinates[0][1] + y * coordinates[2][0] + 1
    assert sp.expand(loop(intensity * test) - intensity * loop(test) - expected * test) == 0
    print('two-polarization intensity loop: exact polynomial identity on test vector')


def calibrated_time_loop():
    # First take the neighbor matrix element |0,0> -> |1,0> or |0,1>.
    # Only the cross term of the incoming spring remains after this projection.
    levels, omega, inertia, stiffness = 6, 1.7, 0.63, 2.1
    lowering = np.diag(np.sqrt(np.arange(1, levels)), 1)
    q = (lowering + lowering.T) / np.sqrt(2 * omega)
    p = (lowering - lowering.T) * (-1j * np.sqrt(omega / 2))
    eye = np.eye(levels)
    number = np.diag(np.arange(levels))
    clock = np.kron(number, eye) + np.kron(eye, number)
    kinetic = (np.kron(p @ p, eye) + np.kron(eye, p @ p)) / 2
    for n in (-2, 0, 3):
        onsite = kinetic + np.diag((n - np.diag(clock))**2 / (2 * inertia))
        for axis, q_site in enumerate((np.kron(q, eye), np.kron(eye, q))):
            q_product = q_site / np.sqrt(2 * omega)
            bond = -stiffness * q_product
            bracket = bond @ onsite - onsite @ bond
            readout = bracket @ clock - clock @ bracket
            for base in ((0, 0), (1, 0), (0, 1), (2, 1)):
                raised = list(base)
                raised[axis] += 1
                inc = np.ravel_multi_index(base, (levels,) * 2)
                out = np.ravel_multi_index(raised, (levels,) * 2)
                coefficient = -stiffness * (omega + (2 * sum(base) + 1 - 2 * n) / (2 * inertia))
                np.testing.assert_allclose(readout[out, inc], coefficient * q_product[out, inc], atol=1e-13)
    print('calibrated two-polarization phase readout: ladder coefficients verified')


def occupation_basis(length):
    return [tuple(int(x in occupied) for x in range(length))
            for occupied in itertools.combinations(range(length), length // 2)]


def transfer(basis, destination, source):
    index = {state: i for i, state in enumerate(basis)}
    result = np.zeros((len(basis), len(basis)))
    for column, state in enumerate(basis):
        if state[destination] or not state[source]:
            continue
        target = list(state)
        target[source], target[destination] = 0, 1
        left, right = sorted((source, destination))
        result[index[tuple(target)], column] = (-1)**sum(state[left + 1:right])
    return result


def laboratory_check():
    length, order, inertia = 4, 5, 0.71
    basis = occupation_basis(length)
    n = np.array(basis)
    eye = np.eye(len(n))
    occupations_a = np.repeat(n, len(n), axis=0)
    occupations_b = np.tile(n, (len(n), 1))
    labels = list(itertools.product(range(order), repeat=length))
    angles = 2 * np.pi * np.array(labels) / order
    spectrum = np.fft.fftfreq(order) * order
    bonds = [transfer(basis, x + 1, x) for x in range(length - 1)]
    hops = [(np.kron(bond, eye), np.kron(eye, bond)) for bond in bonds]
    fast = -sum(h + h.T for pair in hops for h in pair)
    generator = np.random.default_rng(1207)
    vector = generator.normal(size=len(fast)) + 1j * generator.normal(size=len(fast))
    vector /= np.linalg.norm(vector)
    minima, worst = [], 0.0
    for relative_sign in (1, -1):
        charges = (occupations_a - 0.5) + relative_sign * (occupations_b - 0.5)
        onsite = (occupations_a - 0.5) * (occupations_b - 0.5)
        physical = fast + np.diag((length / 4 + relative_sign * onsite.sum(axis=1)) / inertia)
        neutral = eigvalsh(physical)[0]
        for momentum in ((0, 0, 0, 0), (1, 0, 0, 0), (-1, 1, 0, 0)):
            frequencies = np.asarray(momentum) - charges
            fiber = fast + np.diag(np.sum(frequencies**2, axis=1) / (2 * inertia))
            if not any(momentum):
                np.testing.assert_allclose(fiber, physical, atol=1e-14)
            else:
                minima.append(eigvalsh(fiber)[0] - neutral)
            embed = np.exp(1j * angles @ frequencies.T)
            wave = embed * vector
            grid = wave.reshape((order,) * length + (len(fast),))
            output = np.zeros_like(grid)
            for axis in range(length):
                shape = [1] * (length + 1)
                shape[axis] = order
                multiplier = (spectrum**2 / (2 * inertia)).reshape(shape)
                output += np.fft.ifft(np.fft.fft(grid, axis=axis) * multiplier, axis=axis)
            output = output.reshape(wave.shape)
            for x, pair in enumerate(hops):
                for hop, sign in zip(pair, (1, relative_sign)):
                    phase = np.exp(-1j * sign * (angles[:, x + 1] - angles[:, x]))[:, None]
                    output -= phase * (wave @ hop.T) + phase.conj() * (wave @ hop)
            error = np.max(np.abs(output - embed * (fiber @ vector)))
            worst = max(worst, error)
        # A physical local energy loop has an endpoint hop across two bonds.
        # Splitting the charging energy across adjacent bonds adds only onsite/one-bond terms.
        b01 = -sum(h + h.T for h in hops[0]) + np.diag(np.sum(charges[:, :2]**2, axis=1) / (4 * inertia))
        b12 = -sum(h + h.T for h in hops[1]) + np.diag(np.sum(charges[:, 1:3]**2, axis=1) / (4 * inertia))
        loop = b01 @ b12 - b12 @ b01
        hop02 = np.kron(transfer(basis, 0, 2), eye) + np.kron(eye, transfer(basis, 0, 2))
        target = hop02 - hop02.T
        selected = target != 0
        np.testing.assert_allclose(loop[selected], target[selected], atol=1e-14)
    assert worst < 2e-13 and min(minima) > 0.01
    print(f'laboratory intertwining error {worst:.2g}, sampled minimum sector splitting {min(minima):.7f}')


def normalized_mott_gap(inertia):
    """At t=1. Subtract the exponential scale analytically for large inertia."""
    b = 2 * np.pi * inertia
    def integrand(s):
        exponential = math.exp(-s)
        return (2 * math.sqrt(s * (2 + s / b)) * exponential /
                (-math.expm1(-2 * (b + s))))
    integral, error = quad(integrand, 0, np.inf, epsabs=1e-12, epsrel=1e-12)
    assert error < 3e-12
    gap = 16 * inertia * math.exp(-b) * integral / b**1.5
    return gap, (2 * np.pi)**-1.5 * 2 * np.pi * integral


if __name__ == '__main__':
    laboratory_check()
    tensor_intensity_loop()
    calibrated_time_loop()
    samples = [normalized_mott_gap(i) for i in (0.25, 0.5, 1, 3, 20)]
    assert all(a[0] > b[0] > 0 for a, b in zip(samples, samples[1:]))
    assert abs(samples[-1][1] - 1) < 0.004
    print('Lieb-Wu pair gaps (t=1):', ' '.join(f'{gap:.8g}' for gap, _ in samples))
    print(f'weak-coupling gap/asymptote at I=20: {samples[-1][1]:.8f}')
