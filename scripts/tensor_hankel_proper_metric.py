"""Finite sections of the imaginary-boost pair kernel on the Hankel vacuum."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import funm, solve_banded, svdvals
from scipy.special import hankel1e


def pair_symbol(time, z):
    arg = time * z
    h0 = hankel1e(0, arg)
    h1 = hankel1e(1, arg)
    return (h0 - 1j*h1) / (h0 + 1j*h1)


def boost_matrix(size, gain):
    n = np.arange(1, size+1)
    edge = 0.5j*np.sin(gain)*np.sqrt(n[:-1]*n[1:])
    return np.diag(np.cos(gain)*n) + np.diag(edge, 1) + np.diag(edge, -1)


def contour_kernel(size, time, gain, order):
    # Both rays lie in the proven symbol half-plane and enclose the matrix
    # numerical range for 0 <= gain <= 1 and time >= 8.
    points, weights = leggauss(order)
    radii = (1+points)/(1-points)
    weights = 2*weights/(1-points)**2
    n = np.arange(1, size+1)
    edge = -0.5j*np.sin(gain)*np.sqrt(n[:-1]*n[1:])
    band = np.zeros((3, size), complex)
    band[0, 1:] = edge
    band[2, :-1] = edge
    identity = np.eye(size)
    total = np.zeros((size, size), complex)
    for direction in (-1, 1):
        tangent = np.exp(1.40j*direction)
        for radius, weight in zip(radii, weights):
            z = 0.32 + radius*tangent
            band[1, :] = z - np.cos(gain)*n
            resolvent = solve_banded((1, 1), band, identity, check_finite=False)
            total -= direction * weight*tangent*pair_symbol(time, z)*resolvent
    return total/(2j*np.pi)


def gaussian_norm_squared(base, transformed):
    singular = svdvals(transformed)
    assert singular[0] < 1
    log_norm = np.log1p(-np.abs(base)**2).sum() - np.log1p(-singular**2).sum()
    return np.exp(log_norm)


def verify():
    time = 8.0
    base = pair_symbol(time, np.arange(1, 13))
    zero = contour_kernel(12, time, 0, 112)
    assert np.linalg.norm(zero-np.diag(base)) < 1e-11
    cross, _ = funm(boost_matrix(6, 1.0), lambda z: pair_symbol(time, z), disp=False)
    assert np.linalg.norm(cross-contour_kernel(6, time, 1, 112)) < 5e-11
    # Direct differentiated geometric Gaussian width, independent of H1/H0.
    n = np.arange(1, 8)
    delta = 1e-6
    def shape(t):
        return np.exp(1j*n*t)*hankel1e(0, n*t)
    precision = -1j*(shape(time+delta)-shape(time-delta))/(2*delta*shape(time))
    assert np.max(np.abs((n-precision)/(n+precision)-pair_symbol(time, n))) < 2e-9
    print("T=8 gain=1. Finite sections of the analytic kernel")
    for size in (12, 24, 48):
        kernel = contour_kernel(size, time, 1, 128)
        refined = contour_kernel(size, time, 1, 180)
        error = np.linalg.norm(refined-kernel)
        base = pair_symbol(time, np.arange(1, size+1))
        norm = svdvals(refined)[0]
        assert error < 2e-10 and norm < 1/(time*np.cos(1))
        moment = gaussian_norm_squared(base, refined)
        print(f"size {size:2d}  norm {norm:.9f}  form {moment:.9f}  contour change {error:.2g}")
    # Casimir ladder shift and single-particle cyclic-vector boost return.
    from scipy.linalg import expm
    n = np.arange(1, 40)
    edge = 0.5*np.sqrt(n[:-1]*n[1:])
    kx = np.diag(edge, 1) + np.diag(edge, -1)
    for t in (0.3, 0.8, 1.2):
        assert abs(expm(1j*t*kx)[0, 0]-1/np.cosh(t/2)**2) < 2e-13


if __name__ == "__main__":
    verify()
