"""Test the harmonic-extension vacuum with two finite symmetric spin registers."""

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import hankel2
from scipy.stats import binom


def transverse_spin(count):
    k = np.arange(count+1)
    x = (2*k-count)/np.sqrt(count)
    weights = binom.pmf(k, count, 0.5)
    edge = -0.5*np.sqrt((count-k[:-1])*(k[:-1]+1))
    energies, vectors = eigh_tridiagonal(np.full(count+1, count/2), edge)
    assert abs(energies[0]) < 1e-11 and abs(energies[1]-1) < 1e-11
    assert abs(vectors[:, 0] @ np.sqrt(weights)) > 1-2e-13
    return x, weights


def wave(n, time, gain, x, weights):
    masses2 = (gain*np.multiply.outer(x, x))**2
    joint = np.multiply.outer(weights, weights)
    a = masses2/time**2
    omega = np.sqrt(n*n+a)
    sigma = np.sum(joint/(2*omega))
    first = np.sum(joint*a/(2*time*omega**3))
    second = -np.sum(joint*3*n*n*a/(2*time**2*omega**5))
    dispersion = 1/(4*sigma**2)-second/(2*sigma)+(first/(2*sigma))**2
    return sigma, dispersion-n*n


def verify():
    t = 0.8
    target = np.pi*t*abs(hankel2(0, t))**2/4
    prev = None
    for r in (4, 8, 16, 32, 64, 128):
        x, w = transverse_spin(r)
        assert abs(w @ x**4-(3-2/r)) < 1e-12
        assert abs(w @ x**6-(15-30/r+16/r**2)) < 1e-12
        sigma, gap = wave(1, t, 0.5, x, w)
        err = abs(sigma-target)
        if prev is not None:
            assert err < prev
        prev = err
        print(f"spins {r:3d}   variance error {err:.8g}   time squared potential {t*t*gap:.8f}")
    assert err < 6e-4
    # The fourth inverse-momentum coefficient survives leading-order tuning.
    from fractions import Fraction as Q
    for r in range(2, 65):
        m4 = 3-Q(2,r)
        m6 = 15-Q(30,r)+Q(16,r*r)
        a = 2/(m4*m4-1)
        b = a*a*m4*m4
        d = a**3*m6*m6
        assert a*a-b+2*a == 0
        residual = (4*a**3+8*a*a-9*a*b-30*b+5*d)/8
        expected = -Q(5*r*r*(69*r*r-116*r+52),16*(r-1)**2*(2*r-1)**3)
        assert residual == expected < 0
    n, r = 20, 4
    x, w = transverse_spin(r)
    a = 2/((3-2/r)**2-1)
    residual = -5*r*r*(69*r*r-116*r+52)/(16*(r-1)**2*(2*r-1)**3)
    _, gap = wave(n, 1, np.sqrt(a), x, w)
    recovered = (gap-a)*n**4
    assert abs(recovered/residual-1) < 0.035
    print(f"retuned R=4 finite-frequency check {recovered:.6f}   asymptotic {residual:.6f}")


if __name__ == "__main__":
    verify()
