"""Unforced spin-order estimates for the six-channel parent, in its slow clock."""

from itertools import product
from math import sqrt

import numpy as np
import sympy as sy
from scipy.linalg import null_space

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


STIFFNESS = 45 / 4


def occupation_distribution(capacity, radius):
    n = np.arange(capacity // 2 + 1, dtype=float)
    if radius == 0:
        prob = np.zeros_like(n)
        prob[0] = 1
        return n, prob
    amplitudes = np.sqrt(n[1:] * (1 - (n[1:] - 1) / capacity))
    logs = np.r_[0., np.cumsum(2 * np.log(sqrt(capacity) * radius / amplitudes))]
    prob = np.exp(logs - np.max(logs))
    prob /= prob.sum()
    return n, prob


def check_normal_floor(evaluate, length):
    """Use the native stencil, including complex staggered polarizations."""
    volume = length**3
    weight = np.zeros((6, 6), complex)
    stiffnesses = []
    for mode in product(range(length), repeat=3):
        wave = 2 * np.pi * np.asarray(mode) / length
        ell = float(4 * np.sum(np.sin(wave / 2) ** 2))
        stiffnesses.append(ell)
        if mode == (0, 0, 0):
            continue
        _, _, constraint, _ = evaluate(wave)
        tt = null_space(constraint)
        assert tt.shape == (6, 2)
        projector = tt @ tt.conj().T
        staggered_trace = np.r_[np.exp(-1j * wave), np.zeros(3)]
        assert np.linalg.norm(staggered_trace @ tt) < 2e-12
        if np.count_nonzero(mode) == 1:
            axis = int(np.argmax(mode))
            carried = [axis, 3 + axis, 3 + (axis - 1) % 3]
            assert np.linalg.norm(tt[carried]) < 2e-12
        weight += ((1 + ell) * (np.eye(6) - projector) / 4
                   + sqrt(ell) * projector / 2) / volume
    assert abs(np.mean(stiffnesses) - 6) < 2e-13
    assert abs(np.mean(np.square(stiffnesses)) - 42) < 2e-13
    vacuum_floor = np.trace(weight).real
    assert abs(vacuum_floor - (7 - 1 / volume + np.mean(np.sqrt(stiffnesses)))) < 2e-12
    assert np.linalg.eigvalsh(weight)[-1] <= 7 / 4 + 2e-12
    assert vacuum_floor >= 7 - 1 / volume + 11 * sqrt(6) / 12 - 2e-12
    print(f"L={length:2d}  floor={vacuum_floor:.8f}  "
          f"largest flavor weight={np.linalg.eigvalsh(weight)[-1]:.8f}")


def spin_trial(capacity, fraction, stiffness=STIFFNESS):
    """Exact finite-R product expectation. The occupied flavor is xx."""
    t = sqrt(fraction * (1 - fraction))
    target = sqrt(capacity) * t
    n, probability = occupation_distribution(capacity, t)
    mean_n = probability @ n
    mean_b = target * (1 - probability[-1])
    comm_trace = 6 - 7 * mean_n / capacity
    # Center the exact lowering recurrence first, to avoid subtracting O(R)
    # terms to get the O(1) quadrature variance.
    residual = target**2 * probability[-1] * (1 - probability[-1])
    p2 = comm_trace / 2 + target**2 * probability[-2]
    q_variance = comm_trace / 2 + 2 * residual - target**2 * probability[-2]
    q2 = q_variance + 2 * mean_b**2
    regulator = stiffness / capacity
    guards = regulator * (5 * mean_n / (2 * capacity) + probability @ n**3 / capacity**2)
    # Every row kills the constant mean. tr(C_xx^* C_xx)/V = 8+20 = 28
    # on cubes with side >=5; the scalar row uses the two transverse Laplacians.
    penalty = capacity**2 * 28 * residual
    energy = p2 / 2 + 3 * q_variance + regulator * q2 / 2 + guards + penalty
    return energy, mean_n / capacity, probability[-1], penalty


def check_products(evaluate):
    length = 5
    col_norm = np.mean([np.linalg.norm(evaluate(2*np.pi*np.array(k)/length)[2][:, 0])**2
                        for k in product(range(length), repeat=3)])
    assert abs(col_norm - 28) < 2e-12
    for fraction in [0.25, 0.4, 0.47]:
        limit = 7 * (6 - 7 * fraction) / 4 + STIFFNESS * (
            fraction * (1 - fraction) + fraction**3)
        capacities = [4000, 100000, 1500000 if fraction > 0.45 else 500000]
        for capacity in capacities:
            energy, observed, endpoint, penalty = spin_trial(capacity, fraction)
            if capacity == capacities[-1]:
                assert abs(energy - limit) < 0.003
                assert abs(observed - fraction) < 0.0002
                assert penalty < 1e-8
            print(f"R={capacity:6d}  target occupation={fraction:.2f}  "
                  f"e={energy:.7g}  limit={limit:.7f}  fast energy={penalty:.2g}")


def check_microscopic_identities():
    # Single occupied flavor plus its five transverse commutators.
    capacity = 11
    n = np.arange(capacity + 1, dtype=float)
    b = np.diag(np.sqrt(n[1:] * (1 - (n[1:] - 1) / capacity)), 1)
    q = (b + b.T) / sqrt(2)
    p = (b - b.T) / (1j * sqrt(2))
    comm = b @ b.T - b.T @ b
    assert np.allclose(comm, np.diag(1 - 2*n/capacity))
    assert np.allclose((q @ q + p @ p - comm)/(2*capacity),
                       np.diag(n/capacity * (1 - n/capacity + 1/capacity)))
    # The exact dark commutator and nilpotence on a two-site axial restriction.
    lowering1 = np.kron(b, np.eye(len(n)))
    lowering2 = np.kron(np.eye(len(n)), b)
    dark = null_space(lowering1 - lowering2)
    uniform = dark.T @ (lowering1 + lowering2) @ dark / sqrt(2)
    assert dark.shape[1] == capacity + 1
    assert np.linalg.norm(np.linalg.matrix_power(uniform, capacity + 1)) < 1e-8
    assert np.linalg.eigvalsh(uniform @ uniform.T - uniform.T @ uniform)[-1] <= 1 + 1e-12


def check_relaxed_packet(evaluate):
    """Bracket signed finite loads on a polarized background using (137.1)."""
    flavor = np.array([1., -1, 0, 0, 0, 0]) / sqrt(2)
    modes = list(product(range(5), repeat=3))
    local_weight = np.mean([np.linalg.norm(evaluate(2*np.pi*np.array(k)/5)[2] @ flavor)**2
                            for k in modes])
    previous_width = float("inf")
    for length in [6, 10, 16, 24]:
        capacity = length**4
        angles = 2*np.pi*np.arange(length)/length
        f = np.cos(angles) + 0.4 * np.cos(2*angles)
        p = 0.1 * np.sin(angles) / length
        for k in angles:
            assert np.linalg.norm(evaluate([0, 0, k])[2] @ flavor) < 1e-12
        intervals = []
        for sign in [-1, 1]:
            field = 0.19 + sign * 0.16 * f + 1j*p
            expected_lower = length**2 * np.mean(np.diff(np.r_[field.real, field[0].real])**2 + p**2)
            means, costs = [], []
            for value in field:
                n, prob = occupation_distribution(capacity, abs(value))
                mean = value * (1 - prob[-1])
                means.append(mean)
                residual = capacity * abs(value)**2 * prob[-1] * (1 - prob[-1])
                anomalous = capacity * value**2 * (prob[-1] * (1 - prob[-1]) - prob[-2])
                half_comm = (6 - 7 * (prob @ n) / capacity) / 2
                pvar = half_comm + residual - anomalous.real
                qvar = half_comm + residual + anomalous.real
                reg = STIFFNESS/capacity
                guard = reg * (5*(prob @ n)/(2*capacity) + prob @ (n**3)/capacity**2)
                costs.append(capacity**2*local_weight*residual + pvar/2 + 3*qvar
                             + reg*(qvar/2 + capacity*mean.real**2) + guard)
            means = np.array(means)
            assert max(abs(means - field)) < 1e-13
            lower = length**2*np.mean(means.imag**2 + (np.roll(means.real,-1)-means.real)**2)
            upper = lower + length**2*np.mean(costs)/capacity
            assert abs(lower - expected_lower) < 1e-12 and lower < upper
            intervals.append((lower, upper))
        assert abs(intervals[0][0] - intervals[1][0]) < 1e-12
        width = max(upper - lower for lower, upper in intervals)
        assert width < previous_width
        previous_width = width
        print(f"L={length:2d}  signed packet energy intervals "
              f"[{intervals[0][0]:.6f}, {intervals[0][1]:.6f}] and "
              f"[{intervals[1][0]:.6f}, {intervals[1][1]:.6f}]")


def check_curvature_and_far_field(evaluate):
    # Bound the adjoint scalar row on a fixed smooth test as the box grows.
    previous = None
    for length in [8, 16, 32, 64]:
        _, scalar, _, _ = evaluate(2*np.pi*np.array([1, 2, -1])/length)
        adjoint = np.linalg.norm(scalar) * length**2
        expected = sqrt(2) * 6 * (2*np.pi)**2
        assert 0 < adjoint <= expected * (1 + 1e-12)
        if previous is not None:
            assert abs(adjoint - expected) < abs(previous - expected)
        previous = adjoint

    # Exact separated-point components of the 3D TT projector along z.
    x = sy.symbols("x", real=True)
    distance = sy.symbols("d", positive=True)
    radius = sy.sqrt(x*x + distance**2)
    newton = 1/(4*sy.pi*radius)
    bilaplace = -radius/(8*sy.pi)
    xx = (sy.diff(newton, x, 2) + sy.diff(bilaplace, x, 4)/2).subs(x, 0)
    lap_xx = (sy.diff(newton, x, 4)/2).subs(x, 0)
    assert sy.simplify(xx + 1/(16*sy.pi*distance**3)) == 0
    assert sy.simplify(lap_xx - 9/(8*sy.pi*distance**5)) == 0
    print("Separated-point kernels (xx,xx):", xx, lap_xx, "Newton:", newton.subs(x, 0))


def check_regular_spin_cone(evaluate):
    # The projective metric of the analytic trial vector is the complex
    # Hessian of log Z. At real radius its radial and transverse entries are
    # Var(n)/(R*t^2) and E[n]/(R*t^2), respectively.
    radius = 0.4
    capacity = 100000
    n, prob = occupation_distribution(capacity, radius)
    mean = prob @ n
    transverse = mean/(capacity*radius**2)
    radial = (prob @ (n - mean)**2)/(capacity*radius**2)
    assert abs(transverse - 1/0.8) < 2e-4 and abs(radial - 1/0.6) < 2e-4
    direction = np.array([1., -1, 0, 0, 0, 0])/sqrt(2)
    metric = transverse*np.eye(6) + (radial-transverse)*np.outer(direction, direction)
    for axis, expected in [(2, 0.6), (0, 0.8/(1 + 1/12))]:
        wave = np.eye(3)[axis]*0.3
        tt = null_space(evaluate(wave)[2])
        speeds = 1/np.linalg.eigvalsh(tt.conj().T @ metric @ tt)
        assert np.allclose(speeds, [0.8, expected], atol=1e-4)
        print(f"axis {'xyz'[axis]}  finite-R trial speeds={speeds}")


def main():
    symbols, _ = stencil_symbols()
    evaluate = symbol_functions(symbols)
    check_microscopic_identities()
    for length in [3, 5, 8]:
        check_normal_floor(evaluate, length)
    check_products(evaluate)
    check_relaxed_packet(evaluate)
    check_curvature_and_far_field(evaluate)
    check_regular_spin_cone(evaluate)
    trial_ceiling = 35 / 8 + 3 * STIFFNESS / 8
    variance_floor = (7 + 11 * sqrt(6) / 12 - trial_ceiling) / STIFFNESS
    assert 7 + sqrt(6) + 7 / 4 < STIFFNESS
    assert variance_floor > 0.0579
    print(f"trial ceiling={trial_ceiling:.8f}  "
          f"order lower bound={variance_floor:.8f}  "
          f"one-flavor polarization={sqrt(variance_floor/6):.8f}")


if __name__ == "__main__":
    main()
