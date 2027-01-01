"""Finite checks for the infinite-rank smoothed null clock in §15.

The proof uses Wick contractions and a uniform analytic-vector estimate.
Here the first two moments use the full bosonic CCR with a finite list
of modes. The exponential check independently uses truncated oscillator
matrices for one low and one high mode and integrates all partial cuts.
Units are a period of one, a fixed round corner, and one polarization.
"""

from math import factorial, pi

import numpy as np
from scipy.linalg import eigh
from scipy.special import lpmv


EPS = 0.2
WIDTH = 0.12
COUPLING = 0.04
END = 0.81


def radial_coefficients(t, modes):
    omega = 2*pi*np.asarray(modes)
    t = np.asarray(t)[:, None]
    return (COUPLING * (1j*omega - 1/t) * np.exp(1j*t*omega)
            / ((1 + 1j*WIDTH*omega)**2 * np.sqrt(t*omega)))


def infinite_variance_upper(cutoff=128):
    """Integral test bounds both tails of the infinite filtered mode sum."""
    omega = 2*pi*np.arange(1, cutoff+1)
    weights = (1 + (WIDTH*omega)**2)**-2
    d_part = weights @ omega + 1/(2*WIDTH**4*(2*pi)**3*cutoff**2)
    x_part = weights @ (1/omega) + 1/(4*WIDTH**4*(2*pi)**5*cutoff**4)
    return COUPLING**2*(np.log(1/EPS)*d_part + (EPS**-2-1)*x_part/2)


def quadrature(start, end, degree):
    nodes, weights = np.polynomial.legendre.leggauss(degree)
    return (start + end + (end-start)*nodes)/2, weights*(end-start)/2


def wick_moments():
    modes = np.arange(1, 49)
    t, weights = quadrature(EPS, END, 180)
    coeff = radial_coefficients(t, modes)
    number = coeff.conj().T @ (weights[:, None]*coeff)
    pair = coeff.T @ (weights[:, None]*coeff)
    vacuum = np.trace(number).real
    # In a one-particle state the two-creation component contributes
    # an extra 4||pair e_k||² to the second moment of Q.
    first = 2*np.diag(number).real
    second = (2*vacuum*first
              + 4*np.sum(abs(number)**2 + abs(pair)**2, axis=0))
    assert vacuum < infinite_variance_upper()
    print(" mode     excess <Q>      excess <Q²>")
    for k in (2, 4, 8, 16, 32, 48):
        print(f" {k:4}    {first[k-1]:12.6g}    {second[k-1]:12.6g}")
    assert first[-1] < first[1]/1000 and second[-1] < second[1]/1000


def clock_expectations(high_mode, levels):
    """Average exp(Q_v) in the vacuum and on its one-high-quantum excitation."""
    a = np.diag(np.sqrt(np.arange(1, levels)), 1)
    annihilators = (np.kron(a, np.eye(levels)), np.kron(np.eye(levels), a))
    quadratures = []
    for op in annihilators:
        quadratures.extend((op+op.T, 1j*(op-op.T)))
    products = np.array([left @ right for left in quadratures for right in quadratures])
    cut_points, cut_weights = quadrature(EPS, 1, 20)
    # Reuse the radial quadrature at different upper integration limits.
    nodes, weights = quadrature(0, 1, max(60, 4*high_mode))
    means = np.zeros(2)
    for v, weight in zip(cut_points, cut_weights):
        coeff = radial_coefficients(EPS+(v-EPS)*nodes, [1, high_mode])
        features = np.column_stack((coeff[:, 0].real, coeff[:, 0].imag,
                                    coeff[:, 1].real, coeff[:, 1].imag))
        gram = features.T @ (weights[:, None]*features) * (v-EPS)
        q = np.einsum("k,kij->ij", gram.ravel(), products)
        eigenvalues, vectors = eigh(q)
        assert eigenvalues[0] > -1e-12
        means += weight*(abs(vectors[[0, 1]])**2 @ np.exp(eigenvalues))
    return means


def check_angular_resolution():
    """Complete real scalar-harmonic multiplets at three angular positions.

    Each m>0 term combines the cosine and sine harmonics. The finite raw
    Fourier current variance is integrated analytically in radius. Only
    independent canonical channels are counted; this is the fixed-corner
    linear model, with dimensionless angular and coupling factors removed.
    """
    for ell_max in (4, 8, 16):
        modes = (ell_max+1)**2 - 4  # start at angular momentum two
        for z in (-0.8, 0.13, 0.62):
            density = 0.
            for ell in range(2, ell_max+1):
                for m in range(ell+1):
                    density += ((1 if m == 0 else 2) * (2*ell+1)/(4*pi)
                                * factorial(ell-m)/factorial(ell+m)
                                * lpmv(m, ell, z)**2)
            np.testing.assert_allclose(density, modes/(4*pi), rtol=1e-12)
        omega = 2*pi*np.arange(1, ell_max+1)
        radial = np.log(1/EPS)*omega.sum() + (EPS**-2-1)*(1/omega).sum()/2
        scaled = density*radial/(modes*ell_max**2)
        assert scaled > np.log(1/EPS)/4
        print(f"raw cutoff n=L={ell_max}: M={modes}, variance/(M n²)={scaled:.6f}")


if __name__ == "__main__":
    bound = infinite_variance_upper()
    assert 8*bound < 1
    print(f"Infinite radial-mode bound 8V <= {8*bound:.6f}")
    wick_moments()
    gaps = []
    for k in (2, 8, 24):
        means = clock_expectations(k, 6)
        np.testing.assert_allclose(means, clock_expectations(k, 8), atol=2e-9, rtol=0)
        gaps.append(means[1]-means[0])
        print(f"two sampled modes (1,{k}): vacuum clock {means[0]:.9f}, "
              f"one high quantum {means[1]:.9f}, excess {gaps[-1]:.6g}")
    assert 0 < gaps[2] < gaps[1] < gaps[0] and gaps[2] < gaps[0]/100
    check_angular_resolution()
