"""A positive microscopic clock rate and exchange between noncommuting bodies."""

import numpy as np
import scipy.linalg as la
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ive


def block_source(green, terms, coupling):
    roots = []
    for local in terms:
        values, vectors = la.eigh(local)
        assert values.min() > -1e-12
        roots.append((vectors*np.sqrt(np.maximum(values, 0))) @ vectors.conj().T)
    root = la.block_diag(*roots)
    column = np.vstack(roots)
    dressed = np.eye(len(root))+coupling**2*root @ np.kron(green, np.eye(len(terms[0]))) @ root
    return column.conj().T @ la.solve(dressed, column, assume_a="pos")


def fast_spin_check():
    ident = np.eye(2)
    z, x = np.diag([1., -1.]), np.array([[0., 1.], [1., 0.]])
    zero = np.zeros((2, 2))
    h = [1.3*ident+0.7*z, 0.9*ident+0.6*x, zero]
    assert la.norm(h[0] @ h[1]-h[1] @ h[0]) > 0.1
    lower = np.array([[0., 1.], [0., 0.]])
    flips = [np.kron(np.eye(2**j), np.kron(lower, np.eye(2**(2-j)))) for j in range(3)]
    k = np.diag(np.full(3, 2.))-np.diag(np.ones(2), 1)-np.diag(np.ones(2), -1)
    kinetic = sum(k[i, j]*fi.T @ fj for i, fi in enumerate(flips) for j, fj in enumerate(flips))
    coupling = 0.61
    ref = block_source(la.inv(k), h, coupling)
    column = np.vstack(h)
    response = la.solve(np.kron(k, ident)+coupling**2*la.block_diag(*h), column)
    rate = ident-coupling**2*response[-2:]
    expected_rate = rate.T @ rate
    prev = np.inf
    for eps in (0.16, 0.08, 0.04, 0.02, 0.01, 0.005):
        micro = np.kron(kinetic/eps**2, ident)
        rates = []
        for f, term in zip(flips, h):
            local_rate = np.eye(8)+coupling*(f+f.T)/eps+(coupling/eps)**2*f.T @ f
            assert la.eigvalsh(local_rate)[0] > 0.
            micro += np.kron(local_rate, term)
            rates.append(local_rate)
        _, eig = la.eigh(micro, subset_by_index=[0, 1])
        unitary, _ = la.polar(eig[:2])
        band = eig @ unitary.T
        error = la.norm(band.T @ micro @ band-ref, 2)
        read_error = la.norm(band.T @ np.kron(rates[-1], ident) @ band-expected_rate, 2)
        assert max(error, read_error) < prev
        prev = max(error, read_error)
    assert prev < 0.0002
    print(f"positive clock with noncommuting energies: low-block error {error:.3g}, readout error {read_error:.3g}")


def lattice_green(displacement):
    # In three dimensions the heat-kernel integral converges also at zero.
    return quad(lambda t: np.prod(ive(np.abs(displacement), 2*t)), 0., np.inf,
                epsabs=2e-12, epsrel=2e-12, limit=350)[0]


def check_bodies():
    ident = np.eye(2)
    z, x = np.diag([1., -1.]), np.array([[0., 1.], [1., 0.]])
    first = [ident+0.4*z, 0.75*ident+0.6*x]
    second = [1.25*ident-0.5*x, 0.8*ident+0.3*z]
    left = np.array([[0, 0, 0], [1, 0, 0]])
    coupling = 0.61

    def green_matrix(sites):
        return np.array([[lattice_green(p-q) for q in sites] for p in sites])

    self_green = green_matrix(left)
    mass_a = block_source(self_green, first, coupling)
    mass_b = block_source(self_green, second, coupling)
    free = np.kron(mass_a, ident)+np.kron(ident, mass_b)
    strength = 2*coupling**2*np.kron(mass_a, mass_b)/(4*np.pi)
    joined = [np.kron(h, ident) for h in first]+[np.kron(ident, h) for h in second]
    for distance in (8, 16, 32, 64):
        sites = np.vstack((left, left+np.array([0, distance, 0])))
        energy = block_source(green_matrix(sites), joined, coupling)
        relative = la.norm(distance*(free-energy)-strength, 2)/la.norm(strength, 2)
        assert relative < 0.3/distance
    print(f"two extended quantum bodies: relative error in inverse-distance coefficient {relative:.3g} at r=64")


def check_periodic_collapse():
    ident = np.eye(2)
    h = [np.diag([1., 0.4]), np.array([[1., 0.2], [0.2, 0.8]]), 0.35*ident]
    k = 3*np.eye(3)-np.ones((3, 3))
    coupling = 0.61
    source = np.vstack(h)
    response = la.solve(np.kron(k, ident)+coupling**2*la.block_diag(*h), source)
    assert la.norm(sum(h)-coupling**2*source.T @ response) < 1e-13
    assert la.norm(response-np.tile(ident, (3, 1))/coupling**2) < 1e-13
    print("unanchored periodic clock: the limiting internal generator vanishes")


def check_probe_and_light():
    ident = np.eye(2)
    terms = [np.diag([0.7, 1.2]), np.array([[1.1, 0.4], [0.4, 1.]]), np.zeros((2, 2))]
    probe = np.array([[0.8, -0.2], [-0.2, 0.55]])
    green = np.array([[0.36, 0.11, 0.07], [0.11, 0.35, 0.08], [0.07, 0.08, 0.31]])
    coupling = 0.61
    k = la.inv(green)
    response = la.solve(np.kron(k, ident)+coupling**2*la.block_diag(*terms), np.vstack(terms))
    rate_amp = ident-coupling**2*response[-2:]
    derivative = rate_amp.T @ probe @ rate_amp
    step = 2e-5
    def energy(h):
        return block_source(green, [*terms[:2], h*probe], coupling)
    measured = (-3*energy(0.)+4*energy(step)-energy(2*step))/(2*step)
    assert la.norm(measured-derivative, 2) < 2e-9

    def deflection(strength, spatial_rods):
        def index(inv_r):
            potential = strength*inv_r
            if spatial_rods:
                return (1+potential)**3/(1-potential)
            return 1/(1-potential)**2
        turning = brentq(lambda r: r*index(1/r)-1, 0.7, 1., xtol=5e-15)
        def angle(w):
            scaled = (1-w*w)/turning
            return (2*w/turning)/np.sqrt((index(scaled)-scaled)*(index(scaled)+scaled))
        return 2*quad(angle, 0, 1, epsabs=2e-12)[0]-np.pi
    for strength in [0.002, 0.001, 0.0005, 0.00025]:
        clock = deflection(strength, False)/strength
        schwarzschild = deflection(strength, True)/strength
        assert abs(clock-4) < 40*strength and abs(schwarzschild-8) < 80*strength
    print(f"weak-ray deflection divided by a/b: clock {clock:.5f}, Schwarzschild {schwarzschild:.5f}")


if __name__ == "__main__":
    fast_spin_check()
    check_bodies()
    check_periodic_collapse()
    check_probe_and_light()
