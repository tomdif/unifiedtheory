"""Finite-mass shear of the Hodge vacuum and its timelike discontinuity."""
from math import pi, sqrt

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh
from scipy.special import dawsn

WEIGHTS = (1, -3, 3, -1)
SQUARED_MASSES = (1, 2, 3, 4)


def heat_shear(x):
    if x < 1e-6:
        return 1 + x / 6 - x**2 / 20
    y = sqrt(x) / 2
    return (2 + x / 2) * dawsn(y) / y - 1


def euclidean_inverse(z):
    def integrand(t):
        return np.exp(-t) * (-np.expm1(-t))**3 * heat_shear(t * z) / t**2.5
    return z * quad(integrand, 0, np.inf, epsabs=1e-12)[0]


def continued_inverse(z, weights=WEIGHTS, masses=SQUARED_MASSES):
    """Principal boundary value of the mass integrals, with threshold splitting."""
    z = mp.mpc(z)
    g3 = mp.gamma(-mp.mpf(3) / 2)
    g1 = mp.gamma(-mp.mpf(1) / 2)
    result = 0
    for weight, mass2 in zip(weights, masses):
        def integrand(v):
            squared = mass2 + z * v * (1 - v)
            root = mp.sqrt(squared)
            return 2 * g3 * squared * root + z * g1 * root / 2

        points = [0, mp.mpf('0.5')]
        if z.real < -4 * mass2:
            points.insert(1, (1 - mp.sqrt(1 + 4 * mass2 / z.real)) / 2)
        result += weight * (2 * mp.quad(integrand, points) - g3 * mass2**mp.mpf('1.5'))
    return z * result


def cut_polynomial(s, weights=WEIGHTS, masses=SQUARED_MASSES):
    return sum(w * max((s / 4)**2 - t**2, 0) for w, t in zip(weights, masses))


def heat_trace_check(u, frequency):
    """Diagonalize differential operators on a warped metric at a fixed spatial mode.

    k_x²+k_y²=1/u reproduces the Gaussian spatial second moment of the Duhamel
    response. A long Fourier circle controls images in the remaining direction.
    """
    size = 67
    box_scale = 4
    points = 2 * pi * box_scale * np.arange(size) / size
    frequencies = np.fft.fftfreq(size, d=box_scale / size)
    dft = np.fft.fft(np.eye(size), axis=0) / sqrt(size)
    laplacian = (dft.conj().T * frequencies**2) @ dft
    k = 1 / sqrt(2 * u)

    def heat_difference(amplitude):
        phi = amplitude * np.cos(frequency * points)
        velocity = -amplitude * frequency * np.sin(frequency * points)
        acceleration = -frequency**2 * phi
        px, py = k * np.exp(-phi), k * np.exp(phi)
        scalar = laplacian + np.diag(px**2 + py**2)
        vector = np.kron(np.eye(4), scalar)
        for i, (alpha, momentum) in enumerate(((1, px), (-1, py)), 1):
            block = slice(i * size, (i + 1) * size)
            mixing = np.diag(2j * alpha * momentum * velocity)
            vector[:size, block] = mixing
            vector[block, :size] = mixing.conj().T
            vector[block, block] += np.diag(velocity**2 - alpha * acceleration)
        return np.exp(-u * eigvalsh(vector)).sum() - 4 * np.exp(-u * eigvalsh(scalar)).sum()

    flat_trace = np.exp(-u * (frequencies**2 + 2 * k**2)).sum()
    def coefficient(amplitude):
        return heat_difference(amplitude) / (flat_trace * amplitude**2)
    numerical = (4 * coefficient(.0015) - coefficient(.003)) / 3
    expected = u * frequency**2 * heat_shear(u * frequency**2)
    np.testing.assert_allclose(numerical, expected, rtol=2e-6, atol=2e-7)
    return numerical, expected


def main():
    mp.mp.dps = 32
    for q in (.75, 2, 3.5):
        value, expected = heat_trace_check(.8, q)
        print(f"heat Hessian q={q:g}, direct={value:.9f}, predicted={expected:.9f}")
    for z in (.01, 1, 21):
        value = euclidean_inverse(z)
        continued = float(continued_inverse(z).real)
        np.testing.assert_allclose(value, continued, rtol=2e-9)
    for s in (3., 5., 9., 10., 13., 15., 17.):
        inverse = complex(continued_inverse(mp.mpc(s * -1, '1e-20')))
        target = -pi**1.5 * sqrt(s) * cut_polynomial(s)
        np.testing.assert_allclose(inverse.imag, target, atol=2e-11)
        density = -(1 / inverse).imag / pi
        print(f"s/M²={s:g}, cut polynomial={cut_polynomial(s):+.7f}, Gaussian density={density:+.8g}")
    # A second uneven spectrum with three exact vanishing moments.
    for weights, masses in ((WEIGHTS, SQUARED_MASSES), ((5, -9, 5, -1), (1, 2, 4, 7))):
        assert all(sum(w * t**n for w, t in zip(weights, masses)) == 0 for n in range(3))
        lo, hi = masses[0], masses[-1]
        def moment(x):
            return cut_polynomial(4 * x, weights, masses) / x**2
        moment_value = quad(moment, lo, hi, points=masses[1:-1])[0]
        assert abs(moment_value) < 2e-13
        values = [moment(x) for x in np.linspace(lo, hi, 101)]
        assert min(values) < 0 < max(values)
    print("Euclidean continuation and both signed zero-moment checks passed.")


if __name__ == "__main__":
    main()
