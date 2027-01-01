"""Compare a scalar vacuum phase difference on a curved space and a moving metric.

Units have scalar speed and hbar equal to one. All four mass sectors are
ordinary oscillators. The signed sum measures the phase between two branches.
"""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.linalg import block_diag, eigh, expm


def third_difference_nodes(order=12):
    """Distribution of three independent uniform shifts, integrated by panels."""
    nodes, weights = leggauss(order)
    offsets = np.concatenate([(nodes + 1) / 2 + j for j in range(3)])
    left, middle, right = np.split(offsets, 3)
    density = np.concatenate([left**2, -2 * middle**2 + 6 * middle - 3, (3 - right)**2]) / 2
    return offsets, np.tile(weights / 2, 3) * density


OFFSETS, WEIGHTS = third_difference_nodes()


def signed_power(y, step, power):
    """Sum (1,-3,3,-1) of (y+j*step)^power without cancellation in the UV."""
    y = np.asarray(y)
    factor = -step**3 * power * (power - 1) * (power - 2)
    return factor * sum(w * (y + step * z)**(power - 3) for z, w in zip(OFFSETS, WEIGHTS))


def coefficients(x, step):
    # Using the positive finite difference inside the proper-time integral.
    def integral(p):
        def integrand(t):
            return np.exp(-t) * (-np.expm1(-step * t / x))**3 / t**p
        return x**(p - 1) * quad(integrand, 0, np.inf, epsabs=0, epsrel=1e-12)[0]

    return -integral(3) / (32 * np.pi**2), integral(2) / (192 * np.pi**2), integral(1)


def radial_inertia(h, x, step):
    trace = np.trace(h)
    square = np.trace(h @ h)

    def integrand(p):
        y = p * p + x
        t0 = trace**2 * signed_power(y, step, -0.5)
        t1 = -2 * trace**2 * p**2 * signed_power(y, step, -1.5) / 3
        t2 = (trace**2 + 2 * square) * p**4 * signed_power(y, step, -2.5) / 15
        return p**2 * (t0 + t1 + t2) / (128 * np.pi**2)

    return quad(integrand, 0, np.inf, epsabs=2e-15)[0]


def oscillator_response(h, p, x, dimension=14):
    # Differentiate the physical Hamiltonian in a fixed canonical basis.
    omega = np.sqrt(p @ p + x)
    lower = np.diag(np.sqrt(np.arange(1, dimension)), 1)
    field = (lower + lower.T) / np.sqrt(2 * omega)
    momentum = 1j * (lower.T - lower) * np.sqrt(omega / 2)
    field2 = field @ field
    momentum2 = momentum @ momentum

    def hamiltonian(eps):
        metric = np.eye(3) + eps * h
        volume = np.sqrt(np.linalg.det(metric))
        dispersion = p @ np.linalg.solve(metric, p) + x
        return (momentum2 / volume + volume * dispersion * field2) / 2

    energies, states = eigh(hamiltonian(0))
    eps = 1e-5
    vertex = (hamiltonian(eps) - hamiltonian(-eps)) / (2 * eps)
    amplitudes = states[:, 1:].conj().T @ vertex @ states[:, 0]
    measured = np.sum(abs(amplitudes)**2 / (energies[1:] - energies[0])**3)
    expected = (np.trace(h) - p @ h @ p / omega**2)**2 / (64 * omega)
    np.testing.assert_allclose(measured, expected, rtol=2e-8)
    return measured


def sphere_energy(radius, x, step):
    # Round S^3 scalar modes: eigenvalue (n²-1)/r², multiplicity n².
    nmax = int(1200 * radius)
    n = np.arange(1, nmax + 1, dtype=float)
    energies = signed_power((n**2 - 1) / radius**2 + x, step, 0.5)
    # Integrate the leading n^-3 energy tail from nmax+1/2 by midpoint.
    tail = -3 * step**3 * radius**5 / (32 * (nmax + 0.5)**2)
    return np.dot(n**2, energies) / 2 + tail


def dilated_difference(fn):
    # A squared-mass dilation by two multiplies the first three heat
    # coefficients by 4, 2 and 1 respectively.
    return -4 * fn(1) + 5 * fn(2) - fn(4)


def test_flag_feedback():
    # First geometry derivative of the exact reduced influence functional for
    # an arbitrary coherent flag, including a final change of flag basis.
    amplitude = np.array([np.sqrt(0.35), 1j * np.sqrt(0.65)])
    density = np.outer(amplitude, amplitude.conj())
    readout = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    branch_forces = np.array([2., 3.])

    def influence(eps):
        step = np.diag(np.exp(1j * eps * branch_forces))
        return np.trace(readout @ step @ density @ readout.conj().T)

    eps = 1e-5
    force = ((influence(eps) - influence(-eps)) / (2j * eps)).real
    expected = abs(amplitude)**2 @ branch_forces
    np.testing.assert_allclose(force, expected, rtol=2e-9)
    print(f"flag traced force {force:.7f}    relative phase force {branch_forces[0] - branch_forces[1]:.7f}")


def test_conjugate_reference():
    """Evolve noncommuting complex Hamiltonians on two geometry histories."""
    x = np.array([[0, 1], [1, 0]])
    y = np.array([[0, -1j], [1j, 0]])
    z = np.diag([1, -1])

    def local(q, species):
        return (1.1 + species * q) * z + (.4 - q / 3) * x + (.3 + q**2) * y

    def evolve(path, generator, state):
        for q in path:
            state = expm(-.33j * generator(q)) @ state
        return state

    a, b = (lambda q: local(q, .5)), (lambda q: local(q, -.8))
    dual = lambda q: np.kron(a(q), np.eye(2)) - np.kron(np.eye(2), b(q).conj())
    paths = ([0., .2, .8, -.1, 0.], [0., -.4, -.7, .2, 0.])

    def influence(generator, initial):
        plus, minus = (evolve(path, generator, initial) for path in paths)
        return np.vdot(minus, plus)

    vac_a = eigh(a(0))[1][:, 0]
    vac_b = eigh(b(0))[1][:, 0]
    result = influence(dual, np.kron(vac_a, vac_b.conj()))
    expected = influence(a, vac_a) * influence(b, vac_b).conjugate()
    np.testing.assert_allclose(result, expected, atol=2e-14)
    assert 0 < abs(result) < .999
    print(f"conjugate-reference influence error {abs(result - expected):.2e}, visibility {abs(result):.7f}")


def test_resonant_reference_exchange():
    """Two scalar pairs have zero combined energy on a 2π torus."""
    n = 5
    omega = np.sqrt(2.)
    slow_frequency = .8
    geometry_mass = 1.
    lower = np.diag(np.sqrt(np.arange(1, n)), 1)
    coord = (lower + lower.T) / np.sqrt(2 * omega)
    momentum = 1j * (lower.T - lower) * np.sqrt(omega / 2)
    geometry = (lower + lower.T) / np.sqrt(2 * geometry_mass * slow_frequency)

    def vertex(p2, mass2):
        # q=e^y I in three spatial dimensions.
        return (-1.5 * (momentum @ momentum) + (.5 * p2 + 1.5 * mass2) * (coord @ coord)) / 2

    v_a = vertex(1., 1.)
    v_b = vertex(0., 2.)
    interaction = np.kron(np.kron(v_a, np.eye(n)) - np.kron(np.eye(n), v_b.conj()), geometry)
    a, b, k = np.indices((n, n, n))
    energy = (omega * (a - b) + slow_frequency * k).ravel()
    detuned = abs(energy) > 1e-10
    final = np.ravel_multi_index((2, 2, 0), (n, n, n))
    measured = -np.sum(interaction[final, detuned] * interaction[detuned, 0] / energy[detuned]).real
    expected = (v_a[2, 0] * v_b[2, 0].conj()).real / (geometry_mass * (slow_frequency**2 - 4 * omega**2))
    np.testing.assert_allclose(measured, expected, rtol=2e-13)
    assert abs(measured) > .25
    print(f"resonant vacuum-to-two-pair matrix element {measured:.10f}")
    # Traceless shear h=diag(-1,1,0) and an exactly resonant sequence on
    # the same fixed torus. Both selected wave numbers grow with mass.
    for n in (2, 10, 100, 1000):
        mass = float(n)**3
        step = float(n)**4
        energy2 = 2 * mass**2 + step
        vprod = (mass**2 - step) * mass**2 / (8 * energy2)
        transfer = vprod / (geometry_mass * (slow_frequency**2 - 4 * energy2))
        print(f"shear resonance n={n:4d}  second-order element {transfer:.10f}")
    np.testing.assert_allclose(transfer, -1 / (128 * geometry_mass), rtol=3e-6)


def test_exact_reference_transport():
    grid = np.linspace(-1, 1, 13)
    hopping = np.diag(np.ones(len(grid) - 1), 1)
    kinetic = (2 * np.eye(len(grid)) - hopping - hopping.T) / (grid[1] - grid[0])**2
    frames, fast, energies = [], [], []
    for q in grid:
        v = np.array([[np.cos(q), -np.sin(q)], [np.sin(q), np.cos(q)]])
        energy = np.array([q**2 - .5, 2 + q**2 / 3])
        frames.append(v)
        fast.append(v @ np.diag(energy) @ v.T)
        energies.append(energy[0])
    frame = block_diag(*frames)
    h = frame @ np.kron(kinetic, np.eye(2)) @ frame.T + block_diag(*fast)
    fixed = frame.T @ h @ frame
    leakage = np.linalg.norm(fixed[::2, 1::2])
    error = np.linalg.norm(fixed[::2, ::2] - kinetic - np.diag(energies))
    assert leakage < 1e-11 and error < 1e-11
    print(f"exact reference transport leakage {leakage:.2e}, bare-kinetic residual {error:.2e}")


def test_reference_isolation():
    # Both locally propagating excitation clusters have dispersion 2-2cos(k)
    # plus a common positive gap. A contact interaction vanishes on their
    # spatially separated product. Identical residuals have canceling means.
    momentum = .7
    residuals = []
    for width in (16, 32, 64, 128):
        index = np.arange(8 * width)
        taper = np.sin(np.pi * (np.arange(width) + 1) / (width + 1))**2
        packet = np.zeros(8 * width, dtype=complex)
        packet[:width] = taper * np.exp(1j * momentum * index[:width])
        packet /= np.linalg.norm(packet)
        other = np.roll(packet, 4 * width)
        assert np.linalg.norm(packet * other) == 0
        residual = 2 * np.cos(momentum) * packet - np.roll(packet, 1) - np.roll(packet, -1)
        variance = np.linalg.norm(residual)**2 - abs(np.vdot(packet, residual))**2
        residuals.append(np.sqrt(2 * variance))
    assert np.all(np.diff(residuals) < 0) and residuals[-1] < .15 * residuals[0]

    # A global projector changes only the energies of doubles. It keeps
    # all single-side transition denominators, for either inertia sign.
    levels = np.array([0., 1., 2., 5.])
    ordinary, inverted = np.meshgrid(levels, levels, indexing="ij")
    bare = ordinary - inverted
    guarded = bare + 2 * (ordinary > 0) * inverted
    assert np.count_nonzero(bare == 0) == 4 and np.count_nonzero(guarded == 0) == 1
    assert np.min(abs(guarded[guarded != 0])) == 1
    np.testing.assert_array_equal(bare[0], guarded[0])
    np.testing.assert_array_equal(bare[:, 0], guarded[:, 0])
    print(f"separated packet errors {residuals[0]:.6f} -> {residuals[-1]:.6f}; global guard gap 1")


def main():
    x, step = 1.0, 1.0
    density, b, _ = coefficients(x, step)
    masses = x + step * np.arange(4)
    np.testing.assert_allclose(b, [1, -3, 3, -1] @ (masses * np.log(masses)) / (192 * np.pi**2))
    print(f"spatial curvature coefficient b = {b:.12g}")
    cases = {"shear": np.diag([1., -1., 0.]), "scale": np.eye(3),
             "mixed": np.array([[0.3, 0.7, -0.2], [0.7, -1, 0.1], [-0.2, 0.1, 0.4]])}
    for name, h in cases.items():
        actual = radial_inertia(h, x, step)
        adm = b * (np.trace(h @ h) - np.trace(h)**2) / 4
        np.testing.assert_allclose(actual, adm, rtol=5e-10)
        oscillator_response(h, np.array([0.7, -1.3, 0.25]), 1.6)
        print(f"{name:5s}  oscillator integral / b = {actual / b: .9f}  ADM = {adm / b: .9f}")
    rows = []
    for radius in (3, 6, 12, 24):
        volume = 2 * np.pi**2 * radius**3
        inferred = (density * volume - sphere_energy(radius, x, step)) / (volume * 6 / radius**2)
        rows.append(inferred / b)
        print(f"sphere radius {radius:2d}  spatial b(r)/b = {rows[-1]:.9f}")
    assert np.all(np.diff(abs(np.array(rows) - 1)) < 0) and abs(rows[-1] - 1) < .002
    heat = dilated_difference(lambda stretch: np.array(coefficients(stretch * x, stretch * step)))
    np.testing.assert_allclose(heat, [0, 2*b, 0], rtol=2e-12, atol=2e-15)
    ratios = []
    for radius in (3, 6, 12):
        energy = dilated_difference(lambda s: sphere_energy(radius, s * x, s * step))
        inferred = -energy / (12 * np.pi**2 * radius)
        ratios.append(inferred / heat[1])
        print(f"volume and curvature-squared canceled, sphere radius {radius:2d}  b(r)/b = {ratios[-1]:.10f}")
    # On the round sphere the first remaining relative error is O(radius^-4).
    assert abs(ratios[-1] - 1) < 1e-5
    assert 13 < (ratios[-2] - 1) / (ratios[-1] - 1) < 20
    test_flag_feedback()
    test_conjugate_reference()
    test_resonant_reference_exchange()
    test_exact_reference_transport()
    test_reference_isolation()
    heavy = (10., 100., 1000., 10000.)
    for mass in heavy:
        density, b, next_heat_moment = coefficients(mass**2, mass**(4 / 3))
        print(f"mass {mass:7.0f}  192π² b = {192 * np.pi**2 * b:.7f}  "
              f"m² * next heat moment = {mass**2 * next_heat_moment:.7f}")
    assert abs(192 * np.pi**2 * b - 1) < .008 and abs(mass**2 * next_heat_moment - 2) < .025


if __name__ == "__main__":
    main()
