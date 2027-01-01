"""Direct projection, particle-hole resolution and finite-rate filled-band probe.

A shape qubit changes one spring of an otherwise uniform periodic chain.
At each setting six particles fill the six exact zero modes of a twelve-mode
quadratic fermion Hamiltonian. The other clock counts a remote first orbital.
Units set hbar and the coefficient of the elementary band square to one.
"""

import numpy as np
from scipy.integrate import solve_ivp


SITES = 6
EPS = 0.37
MASS_SQUARED = 0.51
READOUT_SITE = 3
RAMP_BASE = 0.14
BOND = np.eye(SITES)[0] - np.eye(SITES)[1]
STIFFNESS_CHANGE = np.outer(BOND, BOND)
IDENTITY = np.eye(SITES)
INCIDENCE = np.roll(IDENTITY, 1, axis=1) - IDENTITY
BASE = MASS_SQUARED * IDENTITY + INCIDENCE.T @ INCIDENCE


def band(shape):
    a = BASE + shape * STIFFNESS_CHANGE
    values, vectors = np.linalg.eigh(a)
    energies = values**2 + EPS**2
    inv_root = (vectors / np.sqrt(energies)) @ vectors.T
    # Fixed, smoothly oriented dark frame. Bright columns are energy eigenstates.
    occupied = np.vstack((-EPS * inv_root, a @ inv_root))
    bright = np.vstack((vectors * values, EPS * vectors)) / np.sqrt(energies)
    row = np.column_stack((a, EPS * IDENTITY))
    return occupied, bright, energies, row


def population(occupied):
    return float(np.vdot(occupied[READOUT_SITE], occupied[READOUT_SITE]).real)


def echo():
    minus, plus = -.25, .58
    occ_minus, bright_minus, _, _ = band(minus)
    occ_plus, bright_plus, _, _ = band(plus)
    overlap = np.linalg.det(occ_plus.T @ occ_minus)
    encoded = overlap * (population(occ_plus) - population(occ_minus))
    routes = []
    for current, bright, other in ((occ_plus, bright_plus, occ_minus),
                                   (occ_minus, bright_minus, occ_plus)):
        marked = current.copy()
        terms = []
        for h in range(SITES):
            for b in range(SITES):
                marked[:, h] = bright[:, b]
                # Replacing the h-th slot fixes the particle-hole phase. All
                # matrices are real here. One insertion of n_y creates one pair.
                transition = current[READOUT_SITE, h] * bright[READOUT_SITE, b]
                terms.append(transition * np.linalg.det(marked.T @ other))
            marked[:, h] = current[:, h]
        routes.append(sum(terms))
    total = encoded + routes[0] - routes[1]
    assert abs(encoded) > 1e-6 and abs(total) < 2e-14

    # Separate exact dark projectors and Slater readout in the single-orbital
    # laboratory basis. No comparison of independently rotated Fock vacua.
    print(f"Dark overlap {overlap:.10f}; remote n(-), n(+) "
          f"{population(occ_minus):.10f}, {population(occ_plus):.10f}")
    print(f"Projected [n,flip] block {encoded:.10e}; excited routes "
          f"{routes[0]:.10e}, {routes[1]:.10e}; full sum {total:.2e}")


def static_weights():
    dark, bright, energies, row = band(RAMP_BASE)
    drow = np.column_stack((STIFFNESS_CHANGE, np.zeros_like(IDENTITY)))
    hprime = drow.T @ row + row.T @ drow
    insert = bright.T @ hprime @ dark
    read = np.outer(bright[READOUT_SITE], dark[READOUT_SITE])
    weights = -2 * np.sum(read * insert, axis=1) / energies
    delta = 1e-4
    static = (population(band(RAMP_BASE + delta)[0])
              - population(band(RAMP_BASE - delta)[0])) / (2 * delta)
    np.testing.assert_allclose(sum(weights), static, rtol=2e-7)
    return weights, energies


def ramp(duration, increment):
    occupied, _, _, row = band(RAMP_BASE)
    change = np.column_stack((STIFFNESS_CHANGE, np.zeros_like(IDENTITY)))
    first = (change.T @ row + row.T @ change) @ occupied
    second = (change.T @ change) @ occupied
    def rhs(t, vector):
        fraction = t / duration
        evolving_row = row + increment * fraction * change
        difference = vector.reshape(2 * SITES, SITES)
        return (-1j * (evolving_row.T @ (evolving_row @ difference)
                       + fraction * first + increment * fraction**2 * second)).ravel()

    # Evolve the exact (Psi(t)-Psi(0))/increment. Isolating the small change
    # avoids losing the real finite-amplitude response to the solver tolerance.
    start = np.zeros_like(occupied, dtype=complex)
    result = solve_ivp(rhs, (0, duration), start.ravel(), method="DOP853",
                       t_eval=[duration], rtol=3e-11, atol=2e-13)
    assert result.success, result.message
    final = occupied + increment * result.y[:, -1].reshape(2 * SITES, SITES)
    assert np.linalg.norm(final.conj().T @ final - IDENTITY) < 1e-10
    return population(final)


def finite_rate():
    weights, energies = static_weights()
    static = sum(weights)
    increment = 4e-5
    print(f"Static derivative {static:.10e}; "
          f"bright gaps {np.array2string(energies, precision=4)}")
    for duration in (.04, .65, 2.7, 11., 30.):
        measured = (ramp(duration, increment) - ramp(duration, -increment)) / (2 * increment)
        predicted = weights @ (1 - np.sinc(energies * duration / np.pi))
        assert abs(measured - predicted) < 3e-10
        print(f"Ramp T={duration:g}, endpoint derivative {measured:.10e}, "
              f"spectral prediction {predicted:.10e}, equilibrium fraction {predicted/static:.6f}")
    # Bounds on the linear response. Signed transitions may overshoot in between.
    assert abs(weights @ (1 - np.sinc(energies * .01 / np.pi))) < .02 * abs(static)
    long_bound = sum(abs(weights) / energies) / (1e4 * abs(static))
    assert long_bound < .005
    print(f"Relative adiabatic error bound at T=10000: {long_bound:.6f}")


if __name__ == "__main__":
    echo()
    finite_rate()
