"""Signed readout and a moving quantum shape on a fixed finite spatial ring.

The fast Hamiltonian is lambda times the square of (A,I), with 48 pi m^3 N
added on the first orbital. All half-filling tests use the same laboratory
site basis. The shape circle is a separate quantum coordinate.
"""

from itertools import combinations
from math import factorial

import numpy as np
from scipy.linalg import block_diag, eigh


SITES = 3
EYE = np.eye(SITES)
LAPSE = np.diag([.61, -.47, .22])
EDGES = EYE - np.roll(EYE, 1, axis=1)
STATES = np.array(list(combinations(range(2 * SITES), SITES)))


def spatial(s):
    # Spatial masses and bond stiffnesses vary smoothly and independently.
    weights = np.exp(.61 * np.cos(s + np.array([.1, 1.9, 3.6])))
    inv_mass_root = np.diag(np.exp(.21 * np.sin(s + np.array([1.4, .2, 3.1]))))
    return inv_mass_root @ EDGES.T @ np.diag(weights) @ EDGES @ inv_mass_root


def hamiltonian(mass, s):
    a = mass**2 * EYE + spatial(s)
    return mass**2 * np.block([[a @ a + 48 * np.pi * mass * LAPSE, a],
                               [a, EYE]])


def plucker(frame):
    first, second, third = frame[STATES].transpose(1, 0, 2)
    return np.einsum("ij,ij->i", first, np.cross(second, third))


def determinant3(a):
    return a[0] @ np.cross(a[1], a[2])


def graph(mass, s):
    c = np.linalg.inv(mass**2 * EYE + spatial(s))
    sigma = 48 * np.pi * mass
    first = sigma * c @ LAPSE @ c
    linear = c @ (EYE + sigma * LAPSE) @ c
    x = first.copy()
    for _ in range(300):
        updated = first - linear @ x + c @ c @ x @ x
        if np.linalg.norm(updated - x) < 6e-16:
            x = updated
            break
        x = updated
    else:
        raise ArithmeticError("The small graph iteration did not contract")
    z = c @ (x - EYE)
    frame = np.vstack((z, EYE))
    # Holomorphic continuation of the real oriented unit Slater state.
    omega = plucker(frame) / np.sqrt(determinant3(EYE + z.T @ z))
    return x, z, omega


def direct(mass, s):
    values, vectors = eigh(hamiltonian(mass, s), driver="evd")
    frame = vectors[:, :SITES]
    omega = plucker(frame)
    omega *= np.sign(determinant3(frame[SITES:]))
    return values, frame @ frame.T, omega


def geometric_derivatives(mass, s):
    radius = .04
    angles = 2 * np.pi * np.arange(24) / 24
    samples = np.array([graph(mass, s + radius * np.exp(1j * angle))[2] for angle in angles])
    return [((factorial(j) / radius**j)
             * np.mean(samples * np.exp(-1j * j * angles[:, None]), axis=0)).real
            for j in (1, 2)]


def check_graph():
    s = .57
    comm = lambda a, b: np.linalg.norm(a @ b - b @ a, 2)
    print(f"Spatial noncommutativity [D(s),D(s+.4)] {comm(spatial(s), spatial(s+.4)):.3f}, "
          f"[D(s),N] {comm(spatial(s), LAPSE):.3f}")
    assert min(comm(spatial(s), spatial(s+.4)), comm(spatial(s), LAPSE)) > .1
    norms = []
    for mass in (7., 10., 14., 20., 28.):
        x, z, omega = graph(mass, s)
        val, proj, exact = direct(mass, s)
        frame = np.vstack((z, EYE))
        projector = frame @ np.linalg.solve(frame.T @ frame, frame.T)
        graph_error = np.linalg.norm(projector - proj)
        energy_error = abs(mass**2 * np.trace(x) - sum(val[:SITES]))
        np.testing.assert_allclose(omega, exact, atol=4e-14)
        # Eigh diagonalizes a matrix of norm O(m^6); also measure the actual
        # signed energy directly on its eigenprojector in a factored basis.
        assert graph_error < 4e-14 and energy_error < 50*np.finfo(float).eps*val[-1]
        occ = eigh(proj)[1][:, -SITES:]
        a = mass**2 * EYE + spatial(s)
        rows = a @ occ[:SITES] + occ[SITES:]
        readout = np.trace(occ[:SITES].T @ LAPSE @ occ[:SITES])
        physical_energy = mass**2 * (np.sum(rows*rows) + 48*np.pi*mass*readout)
        assert abs(physical_energy - mass**2 * np.trace(x)) < 1e-10
        assert val[SITES] - val[SITES - 1] > .8 * mass**6
        one, two = geometric_derivatives(mass, s)
        step = .012
        left2, left, middle, right, right2 = [direct(mass, s+j*step)[2] for j in range(-2, 3)]
        direct_one = (left2 - 8*left + 8*right - right2) / (12*step)
        direct_two = (-left2 + 16*left - 30*middle + 16*right - right2) / (12*step**2)
        assert np.linalg.norm(one-direct_one) < 2e-9 * max(1, np.linalg.norm(one))
        assert np.linalg.norm(two-direct_two) < 2e-9 * max(1, np.linalg.norm(two))
        assert abs(np.dot(omega, one)) < 4e-13
        assert abs(np.dot(omega, two) + np.dot(one, one)) < 6e-12
        norms.append(np.linalg.norm([one, two], axis=1))
        print(f"m={mass:2.0f}: projector error {graph_error:.2e}, direct raw eigenvalue error "
              f"{energy_error:.2e}, factored energy error "
              f"{abs(physical_energy - mass**2 * np.trace(x)):.2e}, "
              f"Slater derivative norms {norms[-1][0]:.5e}, {norms[-1][1]:.5e}")
    # This fixed basis gives C'=O(m^-4) and Z' and Z'' of the same order.
    exponents = np.log(norms[-2] / norms[-1]) / np.log(28 / 20)
    print("Final fixed-ring decay exponents", exponents)
    assert np.all((exponents > 3.85) & (exponents < 4.15))


def second_quantized(h):
    configurations = {tuple(s): i for i, s in enumerate(STATES)}
    matrix = np.zeros((len(STATES), len(STATES)))
    for j, state in enumerate(STATES):
        for hole, old in enumerate(state):
            rest = list(np.delete(state, hole))
            for new in range(h.shape[0]):
                if new in rest:
                    continue
                slot = np.searchsorted(rest, new)
                target = tuple(sorted(rest + [new]))
                matrix[configurations[target], j] += (-1)**int(hole + slot) * h[new, old]
    return matrix


def rotor(mass, size=19):
    angles = 2*np.pi*np.arange(size)/size
    kinetic = np.fft.ifft((.41*np.fft.fftfreq(size, 1/size)**2)[:,None]
                          * np.fft.fft(np.eye(size), axis=0), axis=0).real
    states, energies, fast = [], [], []
    for s in angles:
        x, _, omega = graph(mass, s)
        states.append(omega[:, None])
        energies.append(mass**2 * np.trace(x))
        fast.append(second_quantized(hamiltonian(mass, s)))
    lift = block_diag(*states)
    slow = kinetic + np.diag(energies)
    full_kinetic = np.kron(kinetic, np.eye(len(STATES)))
    full = block_diag(*fast) + full_kinetic
    # This finite-rotor defect is exact, including any Fourier aliasing.
    defect = full_kinetic @ lift - lift @ kinetic
    assert np.linalg.norm(full @ lift - lift @ slow - defect) < 1e-8
    packet = np.exp(.7 * np.cos(angles - .31) + 2j * angles)
    packet /= np.linalg.norm(packet)
    time = .47
    def evolve(h, phi):
        eigenvalues, eigenvectors = eigh(h, driver="evd")
        return eigenvectors @ (np.exp(-1j * time * eigenvalues) * (eigenvectors.T @ phi))

    moving = evolve(slow, packet)
    actual = evolve(full, lift @ packet)
    error = np.linalg.norm(actual - lift @ moving)
    leakage = np.linalg.norm(actual - lift @ (lift.T @ actual))
    bound = time * np.linalg.norm(defect, 2)
    angular_motion = np.linalg.norm(abs(moving)**2 - abs(packet)**2, ord=1)
    print(f"Quantum rotor m={mass:g}: packet motion {angular_motion:.5f}, evolution error "
          f"{error:.3e}, leakage {leakage:.3e}, Duhamel bound {bound:.3e}")
    assert error < bound and angular_motion > .1
    return bound


if __name__ == "__main__":
    check_graph()
    assert rotor(8.) > rotor(14.)
