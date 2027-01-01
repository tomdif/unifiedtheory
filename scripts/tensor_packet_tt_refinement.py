"""Check the time and bandwidth dependence of two-polarization packet refinement."""

from collections import Counter
from itertools import product
from math import cos, exp, log, pi, sin, sinh, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp


LOG_STRETCH = log(0.5) / 2


def bump(t):
    if 0 < t < 1:
        return exp(-1 / (t * (1 - t)))
    return 0.0


BUMP_INTEGRAL = quad(bump, 0, 1, epsabs=1e-14)[0]


def transfer(phase, *, counterdiabatic=False):
    """A compressed smooth time profile. Phase is frequency times duration."""
    def equation(t, data):
        dilation = 0.0 if counterdiabatic else LOG_STRETCH * bump(t) / BUMP_INTEGRAL
        generator = np.array([[dilation, phase], [-phase, -dilation]])
        return (generator @ data.reshape(2, 2)).ravel()

    solution = solve_ivp(equation, (0, 1), np.eye(2).ravel(), method="DOP853",
                         rtol=3e-12, atol=3e-14)
    assert solution.success
    matrix = solution.y[:, -1].reshape(2, 2)
    assert abs(np.linalg.det(matrix) - 1) < 2e-10
    return matrix


def beta(matrix):
    (a, b), (c, d) = matrix
    return (a - d + 1j * (c + b)) / 2


def real_polarization_counts(radius):
    # Each opposite vector pair gives two real waves for each helicity.
    counts = Counter()
    for direction in product(range(-radius, radius + 1), repeat=3):
        squared = sum(component**2 for component in direction)
        if 0 < squared <= radius**2:
            counts[squared] += 2
    return counts


def bloch_pulse(wavenumber, harmonics=7):
    """Finite Galerkin approximation on a spatial period, with lapse/shift mixing."""
    modes = np.arange(-harmonics, harmonics + 1)
    dim = len(modes)
    derivative = 1j * (modes + wavenumber)
    identity = np.eye(dim)
    up = np.diag(np.ones(dim - 1), -1)
    cosine = (up + up.T) / 2
    phase = np.exp(0.6j)
    offset_cosine = (phase * up + phase.conjugate() * up.T) / 2
    sine = (up - up.T) / (2j)

    def equation(t, data):
        field, momentum = data.reshape(2, dim)
        envelope = sin(pi * t)**2
        mass = exp(2 * LOG_STRETCH * t**2 * (3 - 2*t))
        inverse_inertia = (identity + 0.4 * envelope * offset_cosine) / mass
        stiffness = mass * (identity + 0.6 * envelope * cosine)
        shift = 0.23 * envelope * sine
        gradient = derivative * field
        velocity = inverse_inertia @ momentum + shift @ gradient
        flux = stiffness @ gradient + shift @ momentum
        return np.concatenate((velocity, derivative * flux))

    initial = np.zeros((2, dim), dtype=complex)
    initial[:, harmonics] = (1, -1j * wavenumber)
    solution = solve_ivp(equation, (0, 1), initial.ravel(), method="DOP853",
                         first_step=1e-3, rtol=2e-12, atol=2e-15)
    assert solution.success
    field, momentum = solution.y[:, -1].reshape(2, dim)
    mass_ratio = exp(2 * LOG_STRETCH)
    opposite = sqrt(mass_ratio) * (field[harmonics] + momentum[harmonics]
                                    / (1j * mass_ratio * wavenumber)) / 2
    satellites = np.linalg.norm(field[modes != 0])
    return opposite, satellites


def closed_scale_pulse(frequency, amplitude, curvature_coupling):
    """Vacuum pair production from a compact scale-factor perturbation."""
    def equation(t, data):
        sine, cosine = sin(pi*t), cos(pi*t)
        profile = sine**4
        second = 4*pi**2 * (3*sine**2*cosine**2 - sine**4)
        pump = (1 - 6*curvature_coupling) * amplitude*second / (1 + amplitude*profile)
        generator = np.array([[0, frequency], [-frequency + pump/frequency, 0]])
        return (generator @ data.reshape(2, 2)).ravel()

    result = solve_ivp(equation, (0, 1), np.eye(2).ravel(), method="DOP853",
                       rtol=3e-12, atol=3e-14)
    assert result.success
    return abs(beta(result.y[:, -1].reshape(2, 2)))


def main():
    soft = sinh(LOG_STRETCH)
    assert abs(beta(transfer(0)) - soft) < 1e-12
    phases = [0.001, 0.05, 0.125, 1, 4, 12, 32]
    for phase in phases:
        active = beta(transfer(phase))
        assert abs(active - soft) <= phase * exp(abs(LOG_STRETCH)) + 1e-11
        if phase <= 1 / 8:
            assert abs(active) >= abs(soft) / 2
        assert abs(beta(transfer(phase, counterdiabatic=True))) < 1e-11
        print(f"kT={phase:7.3f}  |beta|={abs(active):.9g}")

    counts = real_polarization_counts(3)
    print("fixed torus length 2pi, common cutoff 3, hbar=1")
    energies = []
    for duration in [0.02, 1, 4, 12]:
        energy = 0.0
        log_fidelity = 0.0
        for squared, multiplicity in counts.items():
            frequency = sqrt(squared)
            number = abs(beta(transfer(frequency * duration)))**2
            energy += multiplicity * frequency * number
            log_fidelity -= multiplicity * np.log1p(number) / 2
        energies.append(energy)
        print(f"T={duration:6.2f}  excess energy={energy:.9g}  "
              f"vacuum fidelity={exp(log_fidelity):.9g}")
    assert energies[-1] < energies[0] / 1000

    for largest in [16, 64, 256]:
        radii = [j*j + ell*ell for j in range(1, largest + 1)
                 for ell in range(int(sqrt(j)) + 1)]
        assert len(set(radii)) == len(radii)
        assert max(radii) <= largest * (largest + 1)
        print(f"axial indices 1..{largest}: {len(radii)} distinct radii")

    print("periodic lapse, shift and stiffness, fixed pulse duration")
    for wavenumber in [0.1, 0.01, 0.001, 0.0001]:
        opposite, satellites = bloch_pulse(wavenumber)
        assert abs(opposite - soft) < 2 * wavenumber
        assert satellites > 0.05 * wavenumber
        assert abs(opposite - bloch_pulse(wavenumber, harmonics=5)[0]) < 1e-9
        print(f"k={wavenumber:.5f}  |beta00-beta(0)|={abs(opposite-soft):.8g}  "
              f"satellite field norm/k={satellites/wavenumber:.8g}")

    frequency, amplitude = 2.0, 1e-4
    # The profile is symmetric about t=1/2, so the centered transform is real.
    transform = quad(lambda t: sin(pi*t)**4 * cos(2*frequency*(t - 0.5)), 0, 1)[0]
    expected = 2 * frequency * abs(transform) * amplitude
    for coupling in [0, 1/12, 1/6]:
        measured = closed_scale_pulse(frequency, amplitude, coupling)
        assert abs(measured - abs(1 - 6*coupling)*expected) < 4e-4*expected
        print(f"closed pulse xi={coupling:.6f}  |beta|/linear GR target={measured/expected:.8g}")


if __name__ == "__main__":
    main()
