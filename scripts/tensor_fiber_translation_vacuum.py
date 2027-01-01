"""Check the shear response induced by a real field with one translation symmetry."""

from math import asinh, cosh, pi, sinh, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import roots_legendre


def spacetime_kernel(k, frequency, charge, mass):
    invariant = k**2 - frequency**2
    def integrand(u):
        return (1 - 2 * u)**2 / sqrt(mass**2 + invariant * u * (1 - u))
    return charge**2 * invariant * quad(integrand, 0, 1)[0] / (8 * pi)


def oscillator_kernel(k, frequency, charge, mass):
    # Center the particle momenta at +/- k/2 along z. The substitution
    # p=m sinh(u) and the factored static difference avoid UV subtractions.
    angles, weights = roots_legendre(48)
    angles = pi * (angles + 1)
    def radial(u):
        p = mass * sinh(u)
        px, pz = p * np.cos(angles), p * np.sin(angles)
        e_plus = np.sqrt(mass**2 + px**2 + (pz + k/2)**2)
        e_minus = np.sqrt(mass**2 + px**2 + (pz - k/2)**2)
        x = (e_plus + e_minus) / 2
        y = pz * k / (2 * x)
        product = e_plus * e_minus
        static = y**2 * (5 * x**2 - y**2) / (x * product**3)
        dynamic = frequency**2 / (x * product * (4 * x**2 - frequency**2))
        return (charge**2 * p * mass * cosh(u) / (4 * pi)
                * np.dot(weights, px**2 * (static - dynamic)))
    return quad(radial, 0, 34, epsabs=1e-13)[0]


def check_translation():
    # Charged pair of Fourier modes from the real fiber field. Test an arbitrary
    # nonuniform relabeling with a time dependence through its first derivative.
    n, q = 7, 1.4
    grid = np.indices((n, n))
    phase = .37 * np.cos(2*pi*grid[0]/n) * np.sin(4*pi*grid[1]/n)
    phase_rate = .41 * np.sin(2*pi*(grid[0]+grid[1])/n)
    labels = np.arange(n*n).reshape(n, n)
    unitary = np.diag(np.exp(1j*q*phase.ravel()))
    ident = np.eye(n*n)
    energy = 1.7**2 * ident
    changed = energy.astype(complex)
    for ax in range(2):
        hop = ident[np.roll(labels, -1, axis=ax).ravel()]
        difference = hop - ident
        link = np.exp(1j*q*(phase - np.roll(phase, -1, axis=ax)))
        covariant = link.ravel()[:, None] * hop - ident
        energy = energy + difference.T @ difference
        changed += covariant.conj().T @ covariant
    # First-order form on (field, covariant time derivative of field).
    zero = np.zeros_like(ident)
    generator = np.block([[zero, ident], [-energy, zero]])
    time_link = np.diag(1j*q*phase_rate.ravel())
    transformed = np.block([[time_link, ident], [-changed, time_link]])
    lift = np.kron(np.eye(2), unitary)
    defect = transformed - lift @ generator @ lift.conj().T - np.kron(np.eye(2), time_link)
    error = np.max(np.abs(defect))
    assert error < 1e-13
    print(f"Nonuniform moving-coordinate generator defect = {error:.3g}")


def fiber_mass(q, mass, scale):
    return np.sqrt(mass**2 + q**2 + q**8/scale**6)


def discrete_fiber_moment(length, strain, count, mass, scale):
    q = 2*pi*np.arange(1, count+1)/length
    return np.sum(q**2/fiber_mass(q*np.exp(-strain), mass, scale))/length


def main():
    check_translation()
    mass, charge = 1.35, 0.83
    for k, w in [(0, .5), (.8, 0), (.8, .8), (.8, 1.5), (1.7, .6)]:
        canonical = oscillator_kernel(k, w, charge, mass)
        euclidean = spacetime_kernel(k, w, charge, mass)
        np.testing.assert_allclose(canonical, euclidean, atol=4e-13, rtol=2e-10)
        print(f"k={k:.2f}, w={w:.2f}: canonical {canonical:.10g}, continued determinant {euclidean:.10g}")
    np.testing.assert_allclose(-oscillator_kernel(0, .001, charge, mass)/1e-6,
                               charge**2/(24*pi*mass), rtol=1e-7)
    scale, bare_mass = 1.2, .8
    radial = quad(lambda q: q*q/fiber_mass(q, bare_mass, scale), 0, np.inf)[0]
    for strain in (-.22, 0, .31):
        value = discrete_fiber_moment(40, strain, 200000, bare_mass, scale)
        expected = np.exp(3*strain)*radial/(2*pi)
        np.testing.assert_allclose(value, expected, rtol=6e-5)
        print(f"strain={strain:+.2f}: tower density {value:.9f}, bulk density {expected:.9f}")
    print(f"Bulk inverse shear Newton coefficient = {radial/(3*pi):.10g}")


if __name__ == "__main__":
    main()
