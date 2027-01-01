"""Fixed absolute Newton coefficient in the spatially resolved heavy-mass limit."""
from math import pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import dawsn, exprel, roots_laguerre

U, WEIGHTS = roots_laguerre(64)


def moments(x, delta):
    v = WEIGHTS * exprel(-delta * U)**3
    return x * delta**3 * (v @ U), delta**3 * (v @ U**2)


def shear_shape(z):
    root = np.sqrt(z) / 2
    return (2 + z / 2) * dawsn(root) / root - 1


def main():
    target, momentum = 1.7, 2.1
    for x in (1e2, 1e4, 1e6, 1e8):
        delta = brentq(lambda r: moments(x, r)[0]-target, 0, 2, xtol=2e-15)
        first, second = moments(x, delta)
        np.testing.assert_allclose(first, target, rtol=1e-10)
        assert 2/(1+3*delta)-1e-13 <= x*second/first <= 2+1e-13
        beta = WEIGHTS * exprel(-delta * U)**3 * U
        ratio = (beta @ shear_shape(momentum**2*U/x)) / beta.sum()
        print(f"X={x:g}, d/X={delta:.8g}, fixed curvature weight={first:.9f}, "
              f"X times four-derivative/two-derivative weights={x*second/first:.8f}, "
              f"shear ratio={ratio:.10f}")
    assert abs(ratio-1) < 3e-8
    integrals = [quad(lambda t: t**2 / sqrt(1+t**2) * (t**2/(1+t**2))**j, 0, 1)[0]
                 for j in range(3)]
    v0, v1, v2 = integrals
    residual = (v2-v1**2/v0)/(16*pi**2)
    print(f"Best local normalization slope={v1/v0:.8f}; irreducible inertia per scalar / X={residual:.10g}")
    assert residual > 2.4e-5


if __name__ == '__main__':
    main()
