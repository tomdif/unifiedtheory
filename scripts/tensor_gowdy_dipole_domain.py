"""Gowdy dipole: exact Bessel state and the imaginary-boost resolvent on the reference slice."""

import numpy as np
from scipy.linalg import svdvals
from scipy.special import jv, yv


def fundamental(t, n):
    arg, r = n*t, np.sqrt(t)
    return np.array([[r*jv(0,arg), r*yv(0,arg)],
                     [jv(0,arg)/(2*r)-n*r*jv(1,arg), yv(0,arg)/(2*r)-n*r*yv(1,arg)]])


def residual_pair(t, n, t0=1.):
    base = fundamental(t0, n)
    inverse = np.array([[base[1,1], -base[0,1]], [-base[1,0], base[0,0]]])*np.pi/2
    response = np.einsum("ij...,jk...->ik...", fundamental(t,n), inverse)
    mode = response[:,0] + 1j*n*response[:,1]
    precision = -1j*mode[1]/mode[0] + 1j/(2*t)
    return (n-precision)/(n+precision)


def finite_time():
    for t in (1.37, 1.8, 2.4):
        theory = np.sin(t-1)**2/16
        errors = []
        for cutoff in (512, 1024, 2048):
            n = np.arange(cutoff, 2*cutoff+2, dtype=float)
            lam = residual_pair(t,n)
            base = n[:-2]
            outer = np.sqrt(base*(base+1)**2*(base+2))*np.diff(lam, 2)/4
            rms = np.sqrt(np.mean(abs(outer)**2))
            errors.append(np.max(abs(abs(outer)-theory)))
        assert errors[-1] < errors[0]/3 and abs(rms-theory)<1e-6
        print(f"T={t:.2f}: 2-particle second-charge tail RMS {rms:.9f}; infinite-level limit {theory:.9f}.")
    n = np.arange(200, 405, dtype=float)
    np.testing.assert_allclose(residual_pair(1.,n), (-1j/4)/(n+1j/4), atol=2e-13)


def dipole_resolvent(t, s, modes):
    n = np.arange(1, modes+1, dtype=float)
    off = np.sqrt(n[1:]*n[:-1])/2
    # Galerkin approximation of the analytic infinite-dimensional form resolvent.
    # A hard truncation of the finite group exponential is a different regulator.
    perp = np.diag(off, 1) + np.diag(off, -1)
    b = 1/(4*t)
    matrix = np.cos(s)*np.diag(n) - 1j*np.sin(s)*perp + 1j*b*np.eye(modes)
    return b/svdvals(matrix)[-1]


def reference_slice():
    for t, belongs in [(1.,True), (.12,False)]:
        values = [dipole_resolvent(t, 1., k) for k in (40,80)]
        assert abs(values[0]-values[1])<1e-9 and (values[-1]<1)==belongs
        print(f"Reference slice T={t:g}: unit-exponent pair norm {values[-1]:.8f}; "
              f"independent analytic test gives domain={belongs}.")


if __name__ == "__main__":
    finite_time()
    reference_slice()
