"""Check lapse projection in the actual gapped Gaussian spin-transport packet."""

import numpy as np
from scipy.linalg import expm
from scipy.optimize import brentq

from tensor_lorentz_packet_transport import (
    IDENTITY, PAULI, left_matrix, packet_increment, port_energy,
    real_coordinates, rod, spin_generator,
)


AXES = np.eye(4)
CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def check_flat_pin():
    a, n, m = .25, .7, 1.3
    w, gap = a**2, a**-4
    q_squared = real_coordinates(IDENTITY) @ real_coordinates(IDENTITY)
    overlap = 1 - w + w*np.exp(-q_squared*(m-n)**2/4)
    second = np.array([overlap, np.sqrt(1-overlap**2)])
    pin_n = np.diag([1., 0.])
    pin_m = np.outer(second, second)
    average = gap*(np.eye(2) - (pin_n + pin_m)/2)
    np.testing.assert_allclose(np.linalg.eigvalsh(average)[0], gap*(1-overlap)/2)
    # The two eigenvalues of a central finite difference of the flat pin
    # follow directly from its exact two-ray Gram matrix.
    h = 1e-4
    loss = -w*np.expm1(-q_squared*h**2)
    charge_norm = gap*np.sqrt(loss*(2-loss))/(2*h)
    np.testing.assert_allclose(charge_norm, gap*np.sqrt(w*q_squared/2), rtol=2e-8)
    print(f"Flat ray overlap {overlap:.9f}, minimum mean pin energy "
          f"{np.linalg.eigvalsh(average)[0]:.8f}, lapse-charge vacuum RMS {charge_norm:.6f}")


def gaussian_rate_coefficients(v, holonomy):
    q = real_coordinates(IDENTITY)
    p = real_coordinates(1j*rod(v, dual=True))
    inverse = left_matrix(np.linalg.inv(holonomy))
    precision = np.eye(8) + inverse.T @ inverse
    center = np.linalg.solve(precision, q + inverse.T @ q)
    wave = (inverse.T-np.eye(8)) @ p
    attenuation = (np.linalg.norm(center-q)**2 + np.linalg.norm(inverse@center-q)**2)/2
    log_d = (4*np.log(2) - np.linalg.slogdet(precision)[1]/2
             - wave @ np.linalg.solve(precision, wave)/2)
    return np.exp(log_d), attenuation, wave @ center


def lower_real_overlap(c, a):
    mixing_squared = (1-c)*(1+c)/(4*a*a)
    gap = a**-4
    return -2*mixing_squared/(gap + np.hypot(gap, 2*np.sqrt(mixing_squared)))


def check_interval():
    a = .4
    v = np.array([.07, -.1, .25, .9])
    for parameters in ([0., 0., 0., .1, .2, .8], [.2, -.5, .4, .1, .3, .2]):
        holonomy = expm(spin_generator(np.array(parameters)))
        d, attenuation, phase = gaussian_rate_coefficients(v, holonomy)
        assert attenuation > 0 and 0 < d <= 1
        for n in (0., .7, 1.3, 12.):
            direct = 1 + packet_increment(n*AXES[0], v, holonomy)
            np.testing.assert_allclose(direct, d*np.exp(-attenuation*n*n + 1j*phase*n),
                                       atol=2e-15)
        ends = [port_energy(n*AXES[0], v, holonomy, a)
                for n in (0., np.sqrt(90/attenuation))]
        np.testing.assert_allclose(ends, [lower_real_overlap(c, a)
                                          for c in (1-a*a+a*a*d, 1-a*a)], atol=2e-15)
        assert ends[0] > ends[1]
        print(f"Nontrivial holonomy A={attenuation:.6f}, endpoint energy difference "
              f"{ends[0]-ends[1]:.9f}")


def homogeneous_density(rate, a, lengths, boosts):
    links = [expm(a*b*sigma/2) for b, sigma in zip(boosts, PAULI)]
    energy = 0.
    for i, j, k in CYCLIC:
        loop = links[i] @ links[j] @ np.linalg.inv(links[i]) @ np.linalg.inv(links[j])
        energy += port_energy(rate*AXES[0], lengths[k]*AXES[k+1], loop, a)
    return energy/a**3


def check_two_clocks():
    n_minus, n_plus = .7, 1.3
    lengths = np.ones(3)
    boosts = np.array([-2., 3., 6.])/7
    shifts, defects = [], []
    for a in (.2, .1, .05):
        def energy(n, b0):
            return homogeneous_density(n, a, lengths, np.r_[b0, boosts[1:]])

        def charge(b0):
            return (energy(n_plus, b0) - energy(n_minus, b0))/(n_plus-n_minus)

        root = brentq(charge, -.4, -.2, xtol=1e-14)
        assert abs(charge(root)) < 2e-13
        shifts.append(abs(root-boosts[0]))
        defects.append(abs(energy(1., root)-energy(n_plus, root)))
        # Run the genuine two-level ground-band evolution in the clock parity basis.
        hadamard = np.array([[1., 1.], [1., -1.]])/np.sqrt(2)
        two_rates = np.array([energy(n_minus, -.2), energy(n_plus, -.2)])
        parity_h = hadamard @ np.diag(two_rates) @ hadamard
        time = 2.3
        odd_probability = abs(expm(-1j*time*parity_h)[1, 0])**2
        np.testing.assert_allclose(odd_probability, np.sin(np.diff(two_rates)[0]*time/2)**2)
        print(f"a={a:.2f}, exact two-rate root b1={root:.10f}, "
              f"third-rate energy-density splitting {defects[-1]:.4g}")
    assert shifts[2] < shifts[0]/12
    assert 1e-9 < defects[2] < defects[0]/100


if __name__ == "__main__":
    check_flat_pin()
    check_interval()
    check_two_clocks()
