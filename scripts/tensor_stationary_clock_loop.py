"""Time evolution of a filled stationary-frequency band through a flat coordinate loop."""
from math import pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp


def port(b, slope, mass, guard_gap):
    c = sqrt(1 - b*b)
    L = np.array([[mass, 0], [b * slope, 1], [c * slope, 0]], dtype=complex)
    W = np.array([[-c * slope / mass, 0, 1]], dtype=complex)
    J = np.array([[0, 1], [-1, 0]], dtype=float)
    assert np.linalg.norm(W @ L) < 1e-14
    return 1j * L @ J @ L.conj().T + guard_gap * W.conj().T @ W


def check(slope, mass, guard):
    frequency = np.hypot(abs(slope), mass)
    u = np.array([mass, 0, slope]) / frequency
    v = np.array([0, 1, 0])
    minus, plus = (u + 1j*v) / sqrt(2), (u - 1j*v) / sqrt(2)
    base = port(0, slope, mass, guard)
    np.testing.assert_allclose(base @ minus, -frequency * minus, atol=5e-14)
    np.testing.assert_allclose(base @ plus, frequency * plus, atol=5e-14)
    h = 1e-5
    hprime = (port(h, slope, mass, guard) - port(-h, slope, mass, guard)) / (2*h)
    matrix = abs(np.vdot(plus, hprime @ minus))
    np.testing.assert_allclose(matrix, abs(slope.imag), rtol=1e-9)

    period = pi / frequency
    screening = np.outer(u, u.conj()) + np.outer(v, v)
    gradient_port = np.array([0, 0, 1])
    rotation = np.outer(v, gradient_port) - np.outer(gradient_port, v)
    connection = screening @ (.5j * rotation) @ screening
    np.testing.assert_allclose(np.vdot(plus, (hprime - 2j*frequency*connection) @ minus), 0, atol=2e-10)
    np.testing.assert_allclose((np.eye(3)-screening) @ connection @ minus, 0, atol=1e-13)
    measured = []
    repaired = []
    for epsilon in (.05, .01):
        def rhs(t, psi, transport=False):
            drift = epsilon * (np.cos(2*frequency*t) - np.cos(4*frequency*t)) / 2
            drift_rate = epsilon * frequency * (-np.sin(2*frequency*t) + 2*np.sin(4*frequency*t))
            hamiltonian = port(drift, slope, mass, guard)
            if transport:
                hamiltonian = hamiltonian + drift_rate * connection
            return -1j * hamiltonian @ psi
        result = solve_ivp(rhs, (0., period), minus, method='DOP853', rtol=3e-12, atol=2e-14)
        assert result.success
        psi = result.y[:, -1]
        assert abs(np.linalg.norm(psi)-1) < 2e-10
        measured.append(abs(np.vdot(plus, psi))**2 / epsilon**2)
        with_transport = solve_ivp(lambda t, state: rhs(t, state, True), (0., period), minus,
                                   method='DOP853', rtol=3e-12, atol=2e-14)
        assert with_transport.success
        repaired.append(np.linalg.norm((np.eye(3) - np.outer(minus, minus.conj())) @
                                       with_transport.y[:, -1])**2 / epsilon**2)
    expected = (period * slope.imag / 4)**2
    assert abs(measured[-1]-expected) < 1e-4 * expected
    assert repaired[1] < .1*repaired[0] and repaired[1] < .001*expected
    print(f"guard={guard:g}, slope={slope:.5g}, matrix={matrix:.9g}, "
          f"P/epsilon²={measured[-1]:.9g}, exact limit={expected:.9g}, corrected total {repaired[-1]:.3g}")


def main():
    p, mass = 1.2, sqrt(2)
    for gap in (.4, 8.):
        check(1j*p, mass, gap)
    a = .25
    check(np.expm1(1j*a*p)/a, mass, .4)


if __name__ == '__main__':
    main()
