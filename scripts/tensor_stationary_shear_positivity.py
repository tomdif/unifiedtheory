"""Static separated-shear and moment tests of the finite-mass stationary vacuum."""
from math import exp, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import beta

WEIGHTS = (-1, 3, -3, 1)


def plane_correlator(mass2, distance):
    def integrand(k):
        return k**2 * (k**2 + 12*mass2) * exp(-distance * sqrt(k**2 + 4*mass2))
    return quad(integrand, 0, np.inf, epsabs=1e-15, epsrel=2e-12)[0]


def moment(n):
    # Normalize the physical spectral densities by their common positive 10 factor.
    return ((beta(n - 2, 1.5) + 2*beta(n - 1, 1.5)) *
            sum(w * (4*j)**(2-n) for j, w in enumerate(WEIGHTS, 1)))


def main():
    for n in (3, 4, 5, 8):
        def integrand(s):
            cut = sum(w * (1+8*j/s) * sqrt(max(0., 1-4*j/s)) for j, w in enumerate(WEIGHTS, 1))
            return cut * s**(1-n)
        measured = sum(quad(integrand, lo, hi, epsabs=1e-15)[0]
                       for lo, hi in ((4, 8), (8, 12), (12, 16), (16, np.inf)))
        np.testing.assert_allclose(measured, moment(n), rtol=5e-9)
        assert measured < 0
    np.testing.assert_allclose(moment(3), -3/40, atol=1e-14)

    for distance in (1., 4., 5., 8.):
        individual = np.array([plane_correlator(j, distance) for j in range(1, 5)])
        ratio = np.dot(WEIGHTS, individual) / individual[0]
        upper = -1 + 3 * 2**2.5 * exp(-2*(sqrt(2)-1)*distance) + 32*exp(-2*distance)
        assert ratio <= upper
        if distance >= 5:
            assert upper < -.63
        print(f"M L={distance:g}: signed plane signal / lightest positive signal {ratio:+.9f}, "
              f"analytical upper bound {upper:+.9f}")
    print("Third and higher checked spatial Taylor moments are negative; third = -3/40 (M=1).")


if __name__ == '__main__':
    main()
