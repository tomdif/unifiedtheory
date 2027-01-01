#!/usr/bin/env python3
"""Diagnostics for the analytical uniform auxiliary-band remainder.

Finite checks do not certify the all-volume proof or a physical mass gap.
No positive-coupling Wilson measure is replaced by a toy distribution.
"""
from fractions import Fraction as Q
import itertools
import json
from pathlib import Path

import numpy as np


def constant_checks():
    rb, pb, resolvent = Q(384), Q(1728), Q(1, 6)
    radius = Q(1, 1056)
    self_map = 2 * rb + resolvent * pb
    lipschitz = rb + 2 * resolvent * pb
    assert self_map * radius == 1
    assert lipschitz * radius == Q(10, 11)
    assert pb * radius == Q(18, 11)
    assert 48 * radius == Q(1, 22)
    assert 12 * (1 + 48 * radius) < 15 < 18 * (1 - 48 * radius)
    assert 12 + pb * radius < 15
    # Independent second coefficient in the nonsymmetric graph basis.
    def channel_weight(energy):
        return -Q(energy * (24-energy), 16 * (energy-12))
    weights = {energy: channel_weight(energy) for energy in [0, 18, 24, 26, 32]}
    assert weights[0] == weights[24] == 0
    assert weights[32] == Q(4, 5)
    adjacent = weights[18]/4 + 3*weights[26]/4
    assert adjacent == Q(-3, 28)
    diagonal = weights[32] + 20*adjacent
    assert diagonal == Q(-47, 35)
    assert diagonal + 20*adjacent == Q(-122, 35)
    table = []
    for ratio in [Q(0), Q(1, 4), Q(1, 2), Q(3, 4)]:
        beta = radius * ratio
        remainder = Q(18, 11) * ratio**4 / (1 - ratio**2)
        lower = 12 - Q(122, 35) * beta**2 - remainder
        table.append(dict(beta=str(beta), remainder=str(remainder),
                          lower_bound=str(lower), lower_bound_float=float(lower)))
        if ratio <= Q(1, 2):
            assert lower > Q(1186, 100)
    assert Q(table[2]['remainder']) == Q(3, 22)
    return dict(radius=str(radius), contraction=str(lipschitz * radius),
                effective_norm_bound=str(pb * radius), sample_bounds=table,
                direct_generator_channel_weights={str(e): str(w) for e, w in weights.items()},
                direct_second_coefficient_minimum='-122/35',
                first_band_ceiling=str(12 * (1 + 48 * radius)),
                next_band_floor=str(18 * (1 - 48 * radius)))


def spin_checks():
    def energy(j):
        return 4 * j * (j + 1)

    # Polynomial identity: 2E(x)+3-E(x+1/2)=4x^2.
    # Coefficients in ascending powers, all exact Fractions.
    twice_energy_plus_three = [Q(3), Q(8), Q(8)]
    shifted_energy = [Q(3), Q(8), Q(4)]
    assert [a-b for a, b in zip(twice_energy_plus_three, shifted_energy)] == [0, 0, 4]
    checks = 0
    for twice_j in range(81):
        j = Q(twice_j, 2)
        if j:
            assert energy(j) >= 6 * j
        for jp in [j-Q(1, 2), j+Q(1, 2)]:
            if jp < 0:
                continue
            assert energy(j) <= 2 * energy(jp) + 3
            checks += 1
    # Exact endpoint checks; monotonicity for E'>=18 is analytic:
    # (2E'+12)/(E'-12)=2+36/(E'-12)<=8.
    assert Q(2 * 18 + 12, 18 - 12) == 8
    assert Q(12, 12) <= 8
    assert 2 * 12 + 12 == 36
    return dict(half_integer_transitions_checked=checks,
                polynomial_difference_coefficients=['0', '0', '4'],
                RB_bound='384', PB_bound='1728')


def tensor(matrices):
    answer = np.ones((1, 1), dtype=complex)
    for matrix in matrices:
        answer = np.kron(answer, matrix)
    return answer


def trace_norm(matrix):
    return float(np.linalg.svd(matrix, compute_uv=False).sum())


def plaquette_fourier_checks():
    # pi(U)=U0 tensor U1 tensor conjugate(U2) tensor conjugate(U3).
    # W=(1/2)Tr(U0 U1 U2^-1 U3^-1)=Tr(F pi(U)).
    coefficient = np.zeros((16, 16), dtype=complex)
    terms = 0
    for a, b, c, d in itertools.product(range(2), repeat=4):
        row = np.ravel_multi_index((a, b, d, a), (2, 2, 2, 2))
        col = np.ravel_multi_index((b, c, c, d), (2, 2, 2, 2))
        coefficient[col, row] += .5
        terms += 1
    assert terms == 16 and terms / 2 == 8
    pauli = [np.array([[0, 1], [1, 0]], complex),
             np.array([[0, -1j], [1j, 0]], complex),
             np.array([[1, 0], [0, -1]], complex)]
    generators = [1j * matrix for matrix in pauli]
    norm = trace_norm(coefficient)
    assert norm <= 8 + 1e-12
    derivative_norms = []
    largest_value_error = largest_derivative_error = 0.
    rng = np.random.default_rng(20261115)
    h = 2e-6
    for sample in range(12):
        quaternions = rng.normal(size=(4, 4))
        quaternions /= np.linalg.norm(quaternions, axis=1)[:, None]
        links = [q[0] * np.eye(2) + sum(q[a+1] * generators[a] for a in range(3))
                 for q in quaternions]

        def value(us):
            return np.trace(us[0] @ us[1] @ us[2].conj().T @ us[3].conj().T) / 2

        representation = tensor([links[0], links[1], links[2].conj(), links[3].conj()])
        largest_value_error = max(largest_value_error,
                                 abs(value(links)-np.trace(coefficient @ representation)))
        for link in range(4):
            for generator in generators:
                factors = [np.eye(2, dtype=complex) for _ in range(4)]
                factors[link] = generator if link < 2 else generator.conj()
                derivative_coefficient = coefficient @ tensor(factors)
                derivative_norm = trace_norm(derivative_coefficient)
                assert derivative_norm <= 8 + 1e-12
                if sample == 0:
                    derivative_norms.append(derivative_norm)
                plus, minus = list(links), list(links)
                plus[link] = (np.cos(h)*np.eye(2)+np.sin(h)*generator) @ links[link]
                minus[link] = (np.cos(h)*np.eye(2)-np.sin(h)*generator) @ links[link]
                finite_difference = (value(plus)-value(minus))/(2*h)
                exact = np.trace(derivative_coefficient @ representation)
                largest_derivative_error = max(largest_derivative_error,
                                               abs(finite_difference-exact))
    assert largest_value_error < 1e-12
    assert largest_derivative_error < 3e-10
    return dict(matrix_coefficient_terms=terms, analytical_norm_bound=8,
                numerical_trace_norm=norm, numerical_derivative_norms=derivative_norms,
                random_plaquette_samples=12, derivatives_checked=144,
                largest_value_error=float(largest_value_error),
                largest_derivative_error=float(largest_derivative_error))


def graph_equation_checks():
    # A finite algebraic model, not a lattice discretization. Includes vacuum,
    # a degenerate first band, odd B, and a genuinely nonnormal weighted B.
    energies = np.array([12, 12, 12, 0, 18, 26, 32, 24, 36.], dtype=float)
    n, p = len(energies), 3
    haar = np.diag(energies)
    embedding = np.eye(n)[:, :p]
    symmetry = np.diag([-1] * p + [1] * (n-p))
    rng = np.random.default_rng(1056)
    potential = np.zeros((n, n))
    potential[:p, p:] = rng.normal(size=(p, n-p)) / 4
    potential[p:, :p] = potential[:p, p:].T
    perturbation = -(12 + energies[None, :] - energies[:, None]) * potential / 2
    assert np.allclose(perturbation[:, 3], 0)  # B kills vacuum.
    assert np.allclose(symmetry @ perturbation @ symmetry, -perturbation)
    assert np.linalg.norm(perturbation-perturbation.T) > 1
    inverse = np.zeros(n)
    inverse[p:] = 1 / (energies[p:] - 12)
    resolvent = np.diag(inverse)
    pb = perturbation[:p, :]
    rb = resolvent @ perturbation

    def solve(beta):
        correction = np.zeros((n, p), dtype=complex)
        for iteration in range(500):
            updated = -beta * rb @ (embedding+correction) + beta * resolvent @ correction @ pb @ correction
            if np.linalg.norm(updated-correction) < 1e-15:
                correction = updated
                break
            correction = updated
        else:
            raise AssertionError('toy fixed point failed to converge')
        omega = embedding + correction
        effective = 12 * np.eye(p) + beta * pb @ correction
        residual = np.linalg.norm((haar+beta*perturbation) @ omega-omega @ effective)
        assert residual < 2e-12
        assert np.allclose(omega[:p, :], np.eye(p))
        return omega, effective, residual, iteration+1

    omega_coefficients = [embedding]
    effective_coefficients = [12*np.eye(p)]
    for order in range(1, 9):
        effective_coefficients.append(pb @ omega_coefficients[order-1])
        folded = np.zeros((n, p))
        for j in range(1, order):
            folded += omega_coefficients[order-j] @ effective_coefficients[j]
        omega_coefficients.append(-rb @ omega_coefficients[order-1]+resolvent @ folded)
        if order % 2:
            assert np.linalg.norm(effective_coefficients[order]) == 0
    assert np.allclose(effective_coefficients[2], -pb @ rb @ embedding)

    records = []
    for beta in [1/2112, .01, .01+.005j]:
        omega, effective, residual, iterations = solve(beta)
        minus_omega, minus_effective, _, _ = solve(-beta)
        assert np.linalg.norm(effective-minus_effective) < 1e-13
        assert np.linalg.norm(minus_omega+symmetry @ omega) < 1e-13
        series = sum(beta**k * effective_coefficients[k] for k in range(9))
        series_error = np.linalg.norm(series-effective)
        assert series_error < 1e-11
        full_eigenvalues = np.linalg.eigvals(haar+beta*perturbation)
        band = sorted(full_eigenvalues, key=lambda z: abs(z-12))[:p]
        small = np.linalg.eigvals(effective)
        matching_error = min(max(abs(small[i]-band[permutation[i]]) for i in range(p))
                             for permutation in itertools.permutations(range(p)))
        assert matching_error < 1e-11
        records.append(dict(beta=str(beta), iterations=iterations,
                            intertwining_residual=float(residual),
                            coefficient_series_error=float(series_error),
                            eigenvalue_matching_error=float(matching_error)))
    return dict(model='finite parity-symmetric nonnormal algebra check only',
                coefficient_orders_checked=8, samples=records)


def main():
    output = dict(status='PASS', physical_mass_gap_proved=False,
                  weak_coupling_extension=False, auxiliary_only=True,
                  uniform_remainder_proof='analytical, not certified by finite diagnostics',
                  constants=constant_checks(), spin_transitions=spin_checks(),
                  plaquette_fourier=plaquette_fourier_checks(),
                  graph_equation=graph_equation_checks())
    destination = Path(__file__).resolve().parents[1] / 'tmp/ym-uniform-band-diagnostic.json'
    destination.parent.mkdir(exist_ok=True)
    destination.write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(dict(status=output['status'], diagnostic=str(destination),
                          radius=output['constants']['radius'],
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
