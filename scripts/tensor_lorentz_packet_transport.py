"""Test the real-time action read by a gapped Lorentz transport packet."""

from itertools import combinations, permutations

import numpy as np
from scipy.linalg import expm, expm_frechet


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
IDENTITY = np.eye(2)
PAIRS = list(combinations(range(4), 2))


def parity(indices):
    return (-1) ** sum(x > y for x, y in combinations(indices, 2))


def rod(vector, dual=False):
    spatial = np.einsum("i,ijk->jk", vector[1:], PAULI)
    return vector[0] * IDENTITY - spatial if dual else vector[0] * IDENTITY + spatial


def spin_generator(parameters):
    boosts, rotations = parameters[:3], parameters[3:]
    return np.einsum("i,ijk->jk", (boosts - 1j * rotations) / 2, PAULI)


def real_coordinates(matrix):
    return np.concatenate([matrix.real.ravel(), matrix.imag.ravel()])


def vector_generator(generator):
    """Differentiate Z -> g Z g† on the four Hermitian basis matrices."""
    basis = [IDENTITY, *PAULI]
    images = [generator @ b + b @ generator.conj().T for b in basis]
    return np.array([[(a @ image).trace().real / 2 for image in images] for a in basis])


def epsilon_moment(u, v, generator):
    upper = vector_generator(generator) @ np.diag([-1, 1, 1, 1])
    return -sum(parity(p) * u[p[0]] * v[p[1]] * upper[p[2], p[3]]
                for p in permutations(range(4))) / 2


def left_matrix(g):
    complex_map = np.kron(g, IDENTITY)
    return np.block([[complex_map.real, -complex_map.imag],
                     [complex_map.imag, complex_map.real]])


def packet_increment(u, v, g):
    """Return <f|T(g)f> - 1 by integrating the 8-dimensional Gaussian."""
    q = real_coordinates(rod(u))
    p = real_coordinates(1j * rod(v, dual=True))
    inverse = left_matrix(np.linalg.inv(g))
    precision = np.eye(8) + inverse.T @ inverse
    center = np.linalg.solve(precision, q + inverse.T @ q)
    wave_difference = (inverse.T - np.eye(8)) @ p
    modulus_log = (4 * np.log(2) - np.linalg.slogdet(precision)[1] / 2
                   - np.linalg.norm(center - q)**2 / 2
                   - np.linalg.norm(inverse @ center - q)**2 / 2
                   - wave_difference @ np.linalg.solve(precision, wave_difference) / 2)
    return np.expm1(modulus_log + 1j * (wave_difference @ center))


def port_energy(u, v, holonomy, spacing):
    """Lower eigenvalue of the exact ground/transported-packet block."""
    w = spacing**2
    increment = packet_increment(u, v, holonomy)
    diagonal = w * increment.imag / spacing
    variance = w * (-2 * increment.real - w * abs(increment)**2)
    assert variance >= -3e-14
    offdiag_squared = max(0, variance) / (4 * spacing**2)
    gap = spacing**-4
    separation = gap - diagonal
    return diagonal - 2 * offdiag_squared / (separation + np.hypot(separation, 2 * np.sqrt(offdiag_squared)))


def continuum(rods, connection, derivative):
    total = 0.
    for i, j in PAIRS:
        m, n = sorted(set(range(4)) - {i, j})
        curvature = (derivative[i, j] - derivative[j, i]
                     + connection[i] @ connection[j] - connection[j] @ connection[i])
        total += parity((m, n, i, j)) * epsilon_moment(rods[m], rods[n], curvature)
    return total


def microscopic(rods, connection, derivative, spacing):
    """Compute the local Berry coefficient minus exact local ground energies."""
    a = spacing
    def link(i, position):
        midpoint = position + np.eye(4)[i] * a / 2
        return expm(a * (connection[i] + np.einsum("m,mab->ab", midpoint, derivative[:, i])))

    origin = np.zeros(4)
    total = 0.
    for i, j in PAIRS:
        m, n = sorted(set(range(4)) - {i, j})
        sign = parity((m, n, i, j))
        u, v = rods[m], rods[n]
        if i == 0:
            midpoint_omega = connection[j] + a * derivative[j, j] / 2
            g, dg = expm_frechet(a * midpoint_omega, a * derivative[0, j])
            rate = np.trace(np.linalg.solve(g, dg) @ rod(u) @ rod(v, dual=True)).imag
            side = (np.linalg.solve(g, expm(a * connection[0]) @ g)
                    @ expm(-a * (connection[0] + a * derivative[j, 0])))
            contribution = a**2 * sign * rate - port_energy(sign * u, v, side, a)
        else:
            g = (link(i, origin) @ link(j, a * np.eye(4)[i])
                 @ np.linalg.inv(link(i, a * np.eye(4)[j])) @ np.linalg.inv(link(j, origin)))
            contribution = -port_energy(sign * u, v, g, a)
        total += contribution
    return total / a**3


def check_quantum_rotor():
    """Build physical transport between the Gaussian ray projectors on a circle."""
    count = 19
    w, s, t = .13, 1.4, .8
    angles = np.arange(count) * (4 * np.pi / count)
    step = angles[1]
    j3 = spin_generator(np.eye(6)[5])
    u, v = np.array([s, 0, 0, 0.]), np.array([0., 0, 0, t])
    overlaps = [1 + w * packet_increment(u, v, expm(theta * j3)) for theta in angles]
    gram = np.array([[overlaps[(j-i) % count] for j in range(count)] for i in range(count)])
    values, basis = np.linalg.eigh(gram)
    assert values.min() > -1e-13
    states = np.sqrt(np.maximum(values, 0))[:, None] * basis.conj().T
    identity = np.eye(count)
    compressed = np.zeros((count, count), dtype=complex)
    leakage = 0.
    for i in range(count):
        j = (i + 1) % count
        left = np.outer(states[:, i], states[:, i].conj())
        right = np.outer(states[:, j], states[:, j].conj())
        eigenvalues, eigenvectors = np.linalg.eigh(identity - (right-left) @ (right-left))
        inverse_root = (eigenvectors / np.sqrt(eigenvalues)) @ eigenvectors.conj().T
        transport = (right @ left + (identity-right) @ (identity-left)) @ inverse_root
        leakage = max(leakage, np.linalg.norm((identity-right) @ transport @ left))
        compressed[j, i] = states[:, j].conj() @ transport @ states[:, i]
    kinetic = (2*identity - compressed - compressed.conj().T) / (2*step**2)
    flux = -count * np.angle(overlaps[1])
    expected = (1-np.cos((2*np.pi*np.arange(count) + flux) / count)) / step**2
    np.testing.assert_allclose(np.linalg.eigvalsh(kinetic), np.sort(expected), atol=3e-13)
    assert leakage < 1e-12
    print(f"Pin-transport rotor leakage {leakage:.2g}, finite-circle flux {flux:.8f}, minimum energy {min(expected):.8f}")
    errors = []
    for n in (50, 100, 200):
        overlap = 1 + w * packet_increment(u, v, expm(j3 * (4*np.pi/n)))
        errors.append(abs(-n * np.angle(overlap) - 4*np.pi*w*s*t))
    assert errors[-1] < errors[0] / 12


def check_homogeneous_torsion():
    """Measure the Hessian directly from the spin loops and Gaussian rod returns."""
    rods = np.eye(4)
    derivative = np.zeros((4, 4, 2, 2), dtype=complex)
    axes = np.eye(3)
    def potential(rotations, a, penalty):
        connection = np.zeros((4, 2, 2), dtype=complex)
        displaced = []
        for i in range(3):
            connection[i+1] = spin_generator(np.r_[np.zeros(3), rotations[i]*axes[i]])
            displaced.append(expm(a * vector_generator(connection[i+1])) - np.eye(4))
        energy = -microscopic(rods, connection, derivative, a)
        for i, j in combinations(range(3), 2):
            mismatch = displaced[i] @ rods[j+1] - displaced[j] @ rods[i+1]
            energy -= (4 * penalty / a**2) * np.expm1(-mismatch @ mismatch / 4)
        return energy

    a = .125
    for penalty in [0., .3]:
        curvatures = []
        for direction in [np.ones(3)/np.sqrt(3), np.array([1., -1., 0.])/np.sqrt(2)]:
            step = .004
            curvatures.append((potential(step*direction, a, penalty)
                               + potential(-step*direction, a, penalty)
                               - 2*potential(np.zeros(3), a, penalty)) / step**2)
        predicted = [-2 + 8*penalty, 1 + 2*penalty]
        np.testing.assert_allclose(curvatures, predicted, atol=5e-6, rtol=0)
        print(f"Homogeneous torsion energy Hessian, closure gain {penalty:g}: {np.round(curvatures, 7)}")


def check_connection_equations():
    """Symbolically eliminate all 24 connection components in an adapted frame."""
    import sympy as sp

    gain = sp.Symbol("gain")
    coefficients = sp.symbols("omega:24")
    boosts = [sp.Matrix(coefficients[6*i:6*i+3]) for i in range(4)]
    rotations = [sp.Matrix(coefficients[6*i+3:6*i+6]) for i in range(4)]
    axes = sp.eye(3)
    action = -sum((rotations[0].cross(boosts[i+1])
                   + boosts[0].cross(rotations[i+1]))[i] for i in range(3))
    for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        action += (rotations[i+1].cross(rotations[j+1])
                   - boosts[i+1].cross(boosts[j+1]))[k]
        temporal = boosts[i+1][j] - boosts[j+1][i]
        spatial = rotations[i+1].cross(axes[:, j]) - rotations[j+1].cross(axes[:, i])
        action -= gain * (temporal**2 + spatial.dot(spatial))
    matrix = sp.hessian(action, coefficients)
    blocks = matrix.connected_components()
    assert len(blocks) == 8 and all(len(block) == 3 for block in blocks)
    determinant = sp.factor(sp.prod(matrix.extract(block, block).det() for block in blocks))
    assert sp.expand(determinant + 256 * (2*gain+1)**5 * (4*gain-1)) == 0
    print(f"Exact 24-component connection Hessian determinant {determinant}")


def check_torsion_free_vacuum_competitor():
    """Static volume-one shear rods with their own Levi-Civita spin links."""
    axes = np.eye(4)
    j2, j3 = [spin_generator(row) for row in np.eye(6)[[4, 5]]]
    amplitude = .24
    gain = .3
    target = -amplitude**2 / 2

    def slice_data(x, a):
        u, du = amplitude*np.sin(x), amplitude*np.cos(x)
        lengths = np.array([1., np.exp(u), np.exp(-u)])
        algebra = [0*j3, du*lengths[1]*j3, du*lengths[2]*j2]
        return lengths, ([expm(a*x) for x in algebra],
                         [expm(a*vector_generator(x)) for x in algebra])

    errors = []
    for count in (32, 64, 128, 256):
        a = 2*np.pi / count
        mesh = [slice_data(a*i, a) for i in range(count)]
        energy, closure = 0., 0.
        for cell, (lengths, (spin, vector)) in enumerate(mesh):
            next_lengths, (next_spin, _) = mesh[(cell+1) % count]
            for i, j in combinations(range(3), 2):
                k, = set(range(3)) - {i, j}
                sign = parity((k, i, j))
                across_spin = next_spin[j] if i == 0 else spin[j]
                across_rod = (next_lengths if i == 0 else lengths)[j] * axes[j+1]
                loop = spin[i] @ across_spin @ np.linalg.inv(spin[i]) @ np.linalg.inv(spin[j])
                energy += port_energy(sign*axes[0], lengths[k]*axes[k+1], loop, a) / (count*a**3)
                mismatch = (lengths[i]*axes[i+1] + vector[i] @ across_rod
                            - lengths[j]*axes[j+1] - vector[j] @ (lengths[i]*axes[i+1]))
                mismatch /= lengths[i]*lengths[j]
                closure -= 4*gain*np.expm1(-mismatch @ mismatch / 4) / (count*a**2)
        errors.append(abs(energy + closure - target))
        print(f"Static torus, {count} cells: packet {energy:.9f}, rod cost {closure:.9f}, target {target:.9f}")
    assert errors[-1] < errors[0] / 12 and errors[-1] < 3e-5


def check_alternating_lapse():
    axes = np.eye(4)
    j3 = spin_generator(np.eye(6)[5])
    gain = .3
    ratios = []
    for a in (1/32, 1/128, 1/512):
        r = eps = a**.25
        density = 0.
        for sign in (-1, 1):
            lapse = 1 - eps*sign
            loop = expm(-2*a*r*sign*j3)
            port = port_energy(lapse*axes[0], axes[3], loop, a) / a**3
            displacement_squared = 4*np.sin(a*r/2)**2
            rod_cost = -4*gain*lapse*np.expm1(-displacement_squared/4) / a**2
            density += (port + rod_cost) / 2
        ratio = density / (-2*eps*r/a)
        ratios.append(ratio)
        print(f"Alternating lapse, a=1/{1/a:g}: density {density:.8f}, asymptotic ratio {ratio:.8f}")
    assert abs(ratios[-1]-1) < .001 and ratios == sorted(ratios)


def check():
    rng = np.random.default_rng(51723)
    u, v = rng.normal(size=(2, 4))
    x = spin_generator(rng.normal(size=6))
    moment = epsilon_moment(u, v, x)
    derivative_step = 1e-5
    difference = (packet_increment(u, v, expm(derivative_step * x))
                  - packet_increment(u, v, expm(-derivative_step * x)))
    measured = -(difference / (2 * derivative_step)).imag
    np.testing.assert_allclose(measured, moment, atol=1e-8, rtol=0)
    k1, k2, j3 = (spin_generator(row) for row in np.eye(6)[[0, 1, 5]])
    np.testing.assert_allclose(k1 @ k2 - k2 @ k1, -j3)
    print(f"Gaussian boost/rotation moment {measured:.9f}, epsilon contraction {moment:.9f}")

    rods = np.eye(4) + rng.normal(scale=.16, size=(4, 4))
    connection = np.array([spin_generator(row) for row in rng.normal(scale=.32, size=(4, 6))])
    gradient = np.array([[spin_generator(row) for row in group]
                         for group in rng.normal(scale=.31, size=(4, 4, 6))])
    dr = rng.normal(scale=.25, size=(4, 4))
    dw = np.array([spin_generator(row) for row in rng.normal(scale=.25, size=(4, 6))])
    dx = np.array([[spin_generator(row) for row in group]
                   for group in rng.normal(scale=.25, size=(4, 4, 6))])
    def value_and_force(action):
        def family(t):
            return action(rods + t * dr, connection + t * dw, gradient + t * dx)
        h = 2e-4
        return np.array([family(0), (family(h) - family(-h)) / (2 * h)])

    target = value_and_force(continuum)
    print(f"Continuum action density and directional variation {target}")
    errors = []
    for a in [1/8, 1/16, 1/32, 1/64, 1/128]:
        value = value_and_force(lambda e, c, d: microscopic(e, c, d, a))
        error = np.max(np.abs(value - target))
        errors.append(error)
        print(f"a=1/{1/a:.0f}  density={value[0]:.9f}  variation={value[1]:.9f}  error={error:.3g}")
    assert np.all(np.array(errors[1:]) < .65 * np.array(errors[:-1]))

    # On a flat background the quantum cost of making one link an ordinary rotor
    # is measured independently by overlap moduli. The group angle has period 4 pi.
    w = .13
    h = 2e-4
    for s, t in [(1., 1.), (1.4, .8)]:
        u, v = np.array([s, 0, 0, 0.]), np.array([0., 0, 0, t])
        z = w * packet_increment(u, v, expm(h * j3))
        metric = -(2 * z.real + abs(z)**2) / h**2
        exact = w * (s*s + t*t) / 4 + w * (1-w) * (s*t)**2
        np.testing.assert_allclose(metric, exact, atol=4e-8, rtol=0)
        print(f"Flat-link quantum metric at s={s:g}, t={t:g}: {metric:.8f} (exact {exact:.8f})")
    check_quantum_rotor()
    check_homogeneous_torsion()
    check_connection_equations()
    check_torsion_free_vacuum_competitor()
    check_alternating_lapse()


if __name__ == "__main__":
    check()
