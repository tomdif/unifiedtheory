"""Finite checks of the magnetic-force and neutral-plaquette calculations."""

import math

import numpy as np
from scipy.integrate import quad
from scipy.special import eval_gegenbauer, ive, jv, roots_chebyu


def check_one_loop_wilson_ward():
    """Exact harmonic sectors of one SU(2) variable, truncated for quadrature."""
    x, weights = roots_chebyu(176)
    weights *= 2 / np.pi
    electric, magnetic = 6.0, 1.8
    degree = 48
    levels = np.arange(degree + 1)
    casimir = levels[1:] * (levels[1:] + 2)
    scalar = np.array([eval_gegenbauer(n, 1, x) for n in levels]).T
    radial = np.array([eval_gegenbauer(n - 1, 2, x) for n in levels[1:]]).T
    radial *= -2 * np.sqrt(1 - x**2)[:, None] / np.sqrt(casimir)
    force = -magnetic * np.sqrt(1 - x**2) / 2
    half_weight = np.exp(magnetic * (x - 1) / 2)
    kinetic = ive(levels + 1, electric) / ive(1, electric)

    def weighted_matrix(left, multiplier, right):
        return left.T @ ((weights * multiplier)[:, None] * right)

    def transfer(basis, rates):
        w = weighted_matrix(basis, half_weight, basis)
        return (w * rates) @ w.T

    scalar_transfer = transfer(scalar, kinetic)
    charged_transfer = transfer(radial, kinetic[1:])
    charged_levels, charged_basis = np.linalg.eigh(charged_transfer)
    scalar_levels, scalar_basis = np.linalg.eigh(scalar_transfer)
    lambda_vac, vacuum = scalar_levels[-1], scalar_basis[:, -1]
    assert charged_levels[-1] < lambda_vac
    force_vector = weighted_matrix(radial, force, scalar) @ vacuum
    coefficients = charged_basis.T @ force_vector
    susceptibility = (lambda_vac + charged_levels) / (lambda_vac - charged_levels)
    predicted_gradient = charged_basis @ (susceptibility * coefficients)
    np.testing.assert_allclose(predicted_gradient, np.sqrt(casimir) * vacuum[1:],
                               rtol=1e-11, atol=2e-12)
    contact = 3 * magnetic * np.dot(weights * x, (scalar @ vacuum) ** 2) / 4
    np.testing.assert_allclose(np.dot(susceptibility, coefficients**2), contact,
                               rtol=1e-12, atol=1e-12)
    print(f"Single-loop SU(2) three-color Ward sum and Haar contact: {contact:.10f}")


def check_coherent_band():
    """Test the Sylvester identity and its weighted error for noncommuting inputs."""
    rng = np.random.default_rng(20261118)
    q = 0.97
    p = 1 - (1 - q) / 48
    charge = np.linspace(0, q, 23)[:, None]
    slow = np.linspace(p, 1, 11)[None, :]
    b = rng.normal(size=(charge.size, slow.size))
    x = (slow + charge) / (slow - charge) * b
    np.testing.assert_allclose(x * slow - charge * x, b * slow + charge * b,
                               rtol=1e-13, atol=1e-13)
    root_r = np.sqrt((1 + charge) / (1 - charge))
    y = root_r * b
    z = x / root_r - y
    eta = 4 * (1 - p) * np.sqrt(q) / (p - np.sqrt(q))
    assert np.linalg.norm(z, 2) <= eta * np.linalg.norm(y, 2)
    sym = (b.T @ x + x.T @ b) / 2
    top = np.linalg.eigvalsh(sym)[-1]
    assert (1 - eta) * np.linalg.norm(y, 2) ** 2 <= top
    print(f"Coherent-band relative resolvent error: {np.linalg.norm(z, 2)/np.linalg.norm(y, 2):.6f}")


def check_maxwell_constants():
    nodes, weights = np.polynomial.legendre.leggauss(96)
    k = (nodes + 1) * np.pi / 2
    d = 4 * np.sin(k / 2)**2
    weights = weights / 2
    measure = np.einsum("i,j,k->ijk", weights, weights, weights)
    spatial = d[:, None, None] + d[None, :, None] + d[None, None, :]
    curl_numerator = d[:, None, None] + d[None, :, None]
    theta = 2 * np.arcsinh(np.sqrt(spatial) / 2)
    force_weight = measure * spatial**1.5 / (2 * np.sqrt(spatial + 4))
    plaquette_weight = measure * curl_numerator / np.sqrt(spatial * (spatial + 4))

    np.testing.assert_allclose(np.sum(force_weight / np.tanh(theta/2)), 3, atol=2e-13)
    np.testing.assert_allclose(np.sum(plaquette_weight), 0.5, atol=2e-8)
    j = 96
    heat = np.exp(-j * theta)
    gamma = np.sum(force_weight * heat)
    tail = np.sum(force_weight * 2 * heat / np.expm1(theta))
    covariance = 1.5 * np.sum(plaquette_weight * heat)**2
    np.testing.assert_allclose(j**6 * gamma, 15 / np.pi**2, rtol=0.012)
    np.testing.assert_allclose(j**5 * tail, 6 / np.pi**2, rtol=0.04)
    np.testing.assert_allclose(j**8 * covariance, 1.5 / np.pi**4, rtol=0.012)
    print(f"At {j} ticks, scaled force = {j**6*gamma:.7f}, two-sided tail = "
          f"{j**5*tail:.7f}, neutral covariance = {j**8*covariance:.7f}")

    # A one-color curl has limiting energy density x^3/(6 pi^2).
    # Integrate its self-convolution over the unit energy interval.
    unit = (nodes + 1) / 2
    mass = 1.5 * np.dot(weights, unit**3 * (1-unit)**4) / (4 * (6*np.pi**2)**2)
    np.testing.assert_allclose(mass, 1.5 / (np.pi**4 * math.factorial(8)), rtol=1e-13)


def check_all_orders_heat_example():
    c = 1.6
    for time in (0.5, 1.0, 3.0):
        def integrand(energy):
            density = (energy/c)**3.5 * jv(7, 2*np.sqrt(c*energy))
            return np.exp(-time*energy) * density

        observed, error = quad(integrand, 0, np.inf, epsabs=1e-13, epsrel=5e-13)
        expected = time**-8 * np.exp(-c/time)
        np.testing.assert_allclose(observed, expected, rtol=1e-11, atol=2*error)
    print("Bessel heat difference verified at three positive physical times.")


if __name__ == "__main__":
    check_one_loop_wilson_ward()
    check_coherent_band()
    check_maxwell_constants()
    check_all_orders_heat_example()
