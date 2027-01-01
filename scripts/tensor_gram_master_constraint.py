"""Check the radial Gram ordering, the positive penalty and a moving clock branch."""

import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.linalg import eigh, solve_sylvester


def radial_ordering():
    alpha = sp.symbols("alpha", real=True)
    psi = sp.Function("psi")(alpha)
    volume = sp.exp(alpha)

    def current(f):
        return -sp.I * (sp.diff(f, alpha) + sp.Rational(5, 2) * f)

    def proper(f):
        # Three identical diagonal currents enter the Gram quadratic with
        # coefficient 3-9/2. Off-diagonal currents annihilate radial inputs.
        return -sp.Rational(3, 2) * current(current(f) / volume)

    weight = volume ** sp.Rational(5, 2)
    density_change = weight * sp.sqrt(volume)
    densitized = density_change * proper(sp.sqrt(volume) * psi / weight)
    predicted = sp.Rational(3, 2) * (sp.diff(psi, alpha, 2) - psi / 4)
    assert sp.simplify(densitized - predicted) == 0
    reduced = sp.Rational(3, 2) / volume * (sp.diff(psi, alpha, 2) - sp.diff(psi, alpha))
    assert sp.simplify(weight * proper(psi / weight) - reduced) == 0
    print("Radial ordered operator: exact densitized offset -3/8 at hbar=1")

    def energy(center, densitize):
        def integrand(a):
            x = a - center
            f = np.exp(-x*x / 2) / np.pi**0.25
            first, second = -x*f, (x*x - 1)*f
            value = 1.5 * ((second - f/4) if densitize
                           else np.exp(-a) * (second - first))
            return value**2
        return quad(integrand, center - 12, center + 12, epsabs=1e-14)[0]
    centers = [0, 1, 3, 6]
    for center in centers:
        np.testing.assert_allclose(energy(center, False) / energy(0, False),
                                   np.exp(-2*center), rtol=1e-11)
        np.testing.assert_allclose(energy(center, True), energy(0, True), rtol=1e-12)
    print(f"At log-volume shift 6: proper squared residual ratio {energy(6, False)/energy(0, False):.9f}; "
          f"densitized ratio {energy(6, True)/energy(0, True):.9f}")


def moving_branch():
    n = 5
    annihilate = np.diag(np.sqrt(np.arange(1, n)), 1)
    position = (annihilate + annihilate.T)/np.sqrt(2)
    cubic = 0.04 * np.linalg.matrix_power(position, 3)
    base = np.diag(np.arange(n) + 2)

    def positive_root(a):
        vals, vec = eigh(base + np.exp(4*a/3) * cubic)
        assert vals[0] > 0
        return (vec * np.sqrt(vals)) @ vec.T

    initial = np.eye(n, dtype=complex)[:, 0]
    h = .0007
    def evolve(end):
        sol = solve_ivp(lambda a, x: 1j * positive_root(a) @ x, (0, end), initial,
                        rtol=2e-13, atol=1e-15)
        assert sol.success
        return sol.y[:, -1]
    second = (evolve(h) + evolve(-h) - 2*initial) / h**2
    residual = -second - (base + cubic) @ initial
    root = positive_root(0)
    root_prime = solve_sylvester(root, root, 4*cubic/3)
    np.testing.assert_allclose(residual, -1j * root_prime @ initial, atol=2e-6)
    assert np.linalg.norm(residual) > .01 and abs(cubic[3, 0]) > .02
    print(f"Time-dependent cubic: exact-square-root branch residual {np.linalg.norm(residual):.7f}")


if __name__ == "__main__":
    radial_ordering()
    moving_branch()
