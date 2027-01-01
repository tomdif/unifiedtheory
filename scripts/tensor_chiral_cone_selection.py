"""Independent physical clocks and spatial coframes in a mass-coupled Weyl pair."""
from itertools import product

import numpy as np

PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
IDENTITY = np.eye(2)


def vacuum(va, vb, na, nb, mass, shifts=(0, 0)):
    # Congruence by the inverse square root of the two symplectic time densities.
    left = np.tensordot(va, PAULI, axes=1)
    right = np.tensordot(vb, PAULI, axes=1)
    mixing = np.sqrt(na * nb) * mass * IDENTITY
    h = np.block([[na * left + shifts[0] * IDENTITY, mixing],
                  [mixing, -nb * right + shifts[1] * IDENTITY]])
    levels = np.linalg.eigvalsh(h)
    scalar_energy = na * np.hypot(np.linalg.norm(va), mass) + nb * np.hypot(np.linalg.norm(vb), mass)
    return scalar_energy + np.minimum(0, levels).sum()


def angle_and_clock_check():
    rng = np.random.default_rng(193)
    min_gap = np.inf
    for _ in range(700):
        va, vb = rng.normal(size=(2, 3))
        na, nb, mass = np.exp(rng.uniform(-1, 1, 3))
        a, b = np.linalg.norm(va), np.linalg.norm(vb)
        budget = na * np.hypot(a, mass) + nb * np.hypot(b, mass)
        upper = np.hypot(na * a + nb * b, 2 * mass * np.sqrt(na * nb))
        e = vacuum(va, vb, na, nb, mass)
        assert e >= budget - upper - 1e-12
        assert budget - upper >= mass**2 * (na - nb)**2 / (budget + upper) - 1e-12
        np.testing.assert_allclose(vacuum(va, va, na, na, mass), 0, atol=2e-13)
        min_gap = min(min_gap, e)
    print(f"Random unequal clocks/frames (700 modes), smallest excess {min_gap:.8g}")


def lattice_check():
    n, a, r, m = 5, .8, .7, .9
    ea = np.array([[1., .2, 0], [0, .82, .1], [.03, 0, 1.1]])
    eb = np.array([[1.1, .25, .15], [.1, .95, .1], [0, .02, .85]])
    aligned, spatial, clock, joint = np.zeros(4)
    for k in product(2 * np.pi * np.arange(n) / n, repeat=3):
        p = np.sin(k) / a
        mass = m + r * (1 - np.cos(k)).sum() / a
        va, vb = ea @ p, eb @ p
        aligned += vacuum(va, va, 1., 1., mass)
        spatial += vacuum(va, vb, 1., 1., mass)
        clock += vacuum(va, va, .75, 1.25, mass)
        joint += vacuum(va, vb, .75, 1.25, mass)
    bound_h = m + 6 * r / a + np.sqrt(3) * max(np.linalg.norm(ea, 2), np.linalg.norm(eb, 2)) / a
    lower = m**2 * np.linalg.norm(ea - eb)**2 / (8 * a**2 * bound_h**3)
    assert abs(aligned) < 1e-10 and spatial / n**3 > lower
    assert min(clock, joint) > 0
    print(f"5³ grid per-site excess, alignment {aligned / n**3:.3g}, spatial {spatial / n**3:.9g}, "
          f"clock {clock / n**3:.9g}, both {joint / n**3:.9g}")


def kinetic_hessian_check():
    v = np.array([.8, .4, -.3])
    u = np.array([.3, -.6, .2])
    m, n, dn, eps = 1.7, .9, -.4, .001
    omega = np.hypot(np.linalg.norm(v), m)
    predicted = m**2 * dn**2 / (n * omega) + n * m**2 * np.dot(u, u) / omega**3
    measured = vacuum(v + eps * u, v - eps * u, n + eps * dn, n - eps * dn, m) / eps**2
    np.testing.assert_allclose(measured, predicted, rtol=2e-6)
    shift = .15
    shift_cost = vacuum(v, v, 1, 1, m, (shift, -shift))
    p = np.linalg.norm(v)
    exact_shift = 2 * omega - np.hypot(p + shift, m) - np.hypot(p - shift, m)
    np.testing.assert_allclose(shift_cost, exact_shift, rtol=1e-12)
    assert shift_cost < 0
    print(f"Clock/frame quadratic coefficient {measured:.8f}, predicted {predicted:.8f}; "
          f"relative shift excess {shift_cost:.8f}")


if __name__ == "__main__":
    angle_and_clock_check()
    lattice_check()
    kinetic_hessian_check()
