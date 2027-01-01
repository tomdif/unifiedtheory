"""Compare finite-resolution TT oscillator vacua to the massless circle vacuum."""

import numpy as np
from numpy.polynomial.legendre import leggauss


def stiffness_difference(n_over_m, order=1):
    """Compute r-1 without subtracting close numbers, using its angular integral."""
    nodes, weights = leggauss(12)
    x = (nodes + 1.0) / 2.0
    q = n_over_m[:, None]**2 * x**2 / 4.0
    error = q / (1.0 + q)
    for j in range(1, order):
        error *= q / (2.0**j + q)
    return -1.5 * error @ (weights * x**2)


def measurements(cutoff, mass, order=1):
    n = np.arange(1, cutoff + 1, dtype=float)
    difference = stiffness_difference(n / mass, order)
    eta = np.log1p(difference) / 4
    # Two real oscillators (one traveling-wave pair) per positive n.
    lost_log_probability = np.log1p(np.sinh(eta)**2).sum()
    particles = 2 * np.sinh(eta) @ np.sinh(eta)
    relative_frequency_shift = np.expm1(2 * eta)
    excess_energy = (n / 2) @ relative_frequency_shift**2
    return np.array([lost_log_probability, particles, excess_energy])


def verify():
    k = np.array([0.1, 0.5, 2., 4.])
    explicit = 12 / k**2 * (1 - 2*np.arctan(k/2)/k)
    np.testing.assert_allclose(stiffness_difference(k) + 1, explicit, atol=3e-12)
    # Independent normalized Gaussian overlap in the Schrödinger representation.
    from scipy.integrate import quad
    n, mass = 7., 9.
    omega = n * np.sqrt(1 + stiffness_difference(np.array([n/mass]))[0])
    amplitude = quad(lambda x: (n*omega)**0.25/np.sqrt(np.pi)
                     * np.exp(-(n+omega)*x*x/2), -np.inf, np.inf)[0]
    expected_log_loss = -4*np.log(amplitude)
    direct = measurements(7, mass)[0] - measurements(6, mass)[0]
    np.testing.assert_allclose(direct, expected_log_loss, atol=6e-14)
    target = np.array([9/32000, 9/16000, 3/6400])
    for cutoff in (256, 4096, 65536):
        for power in (1., 1.25, 1.5):
            mass = cutoff**power
            value = measurements(cutoff, mass)
            print(f"N={cutoff:5d}, m=N^{power:.2f}, -log fidelity={value[0]:.8g}, "
                  f"particles={value[1]:.8g}, excess energy={value[2]:.8g}")
        mass = cutoff**1.25
        scaled = measurements(cutoff, mass) * np.array([1., 1., 1./cutoff])
    np.testing.assert_allclose(scaled, target, rtol=.003)
    np.testing.assert_allclose(measurements(cutoff, cutoff**1.5)[2], target[2], rtol=.0002)
    assert measurements(cutoff, float(cutoff))[0] > 10
    for order in (2, 3, 4, 6):
        nodes = 2.0**(-np.arange(order))
        weights = np.array([np.prod(np.delete(nodes, j) /
                            (np.delete(nodes, j)-nodes[j])) for j in range(order)])
        combined = sum(weight*stiffness_difference(k*np.sqrt(node))
                       for node, weight in zip(nodes, weights))
        np.testing.assert_allclose(combined, stiffness_difference(k, order), atol=2e-13)
        value = measurements(cutoff, float(cutoff), order)
        print(f"N=m={cutoff}, {order} masses, max mass/m={2**((order-1)/2):.3f}, "
              f"-log fidelity={value[0]:.4e}, excess energy={value[2]:.4e}")
    assert value[0]<1e-13 and value[2]<1e-8


if __name__ == "__main__":
    verify()
