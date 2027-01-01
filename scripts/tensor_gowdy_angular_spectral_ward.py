"""Target angular Ward identities, network resolvent, and finite-energy horizontal weight."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh_tridiagonal


def rotation_check():
    x = np.array([0.0j, 0.82+0.2j, -0.12+0.9j, -0.3-0.07j])
    theta = np.exp(2j*np.pi*np.arange(2048)/2048)
    tau = 1j*(1+x[:, None]*theta)/(1-x[:, None]*theta)
    height, horizontal = tau.imag, tau.real
    s = (1+abs(x)**2)/(1-abs(x)**2)
    distance = 1+2*abs(x[:, None]-x[None, :])**2/np.outer(1-abs(x)**2,1-abs(x)**2)
    expected = np.add.outer(s, s)/(1+distance)
    np.testing.assert_allclose(height @ height.T/len(theta), expected, atol=1e-13)
    np.testing.assert_allclose(horizontal @ horizontal.T/len(theta), expected-1, atol=1e-13)


def network():
    # Three-edge Dirichlet network with two mobile vertices and asymmetric pins.
    nodes, weights = leggauss(120)
    p = 7*nodes
    fi, fj = np.exp(p[:, None]), np.exp(p[None, :])
    left, mid, right = 1.1*fi, .8*fi*fj, 1.4*fj
    det = left*mid + mid*right + right*left
    action = 1.1*np.cosh(p[:, None]) + .8*np.cosh(p[:, None]-p[None, :]) + 1.4*np.cosh(p[None, :])
    measure = np.outer(weights, weights)*np.exp(-action)*fi*fj/np.sqrt(det)
    measure /= measure.sum()
    inv = [(mid+right)/det, mid/det, (left+mid)/det]
    ward = np.array([np.sum(measure*(y-1)) for y in (1/fi**2, 1/(fi*fj), 1/fj**2)])
    mean = np.array([np.sum(measure*g) for g in inv])
    np.testing.assert_allclose(mean, ward, atol=1e-12)
    print('network inverse entries', *mean, 'largest angular-Ward residual', max(abs(mean-ward)))


def sector_ground(rows, energy_window):
    # One mobile shape with both endpoints fixed. Include nonzero angular
    # momentum through its exact hyperbolic centrifugal term.
    kinetic, coupling, xmax = 0.5, 1.0, 23
    h = (xmax-1)/rows
    faces = 1+h*np.arange(rows+1)
    x = (faces[1:]+faces[:-1])/2
    rho = np.sqrt((x-1)/(x+1))
    conduct = kinetic*(faces**2-1)/h**2
    diag = conduct[:-1]+conduct[1:]+2*coupling*(x-1)
    diag[-1] += conduct[-1]
    off = -conduct[1:-1]
    e0, states = eigh_tridiagonal(diag, off, select='i', select_range=(0, 0))
    ground = states[:, 0]
    prob = ground**2
    cutoff_weight, first_weight = 0.0, 0.0
    first_lower = 2*(prob @ rho**2) - kinetic*(prob @ (1-rho**2)**2)/energy_window
    for m in range(1, 7):
        diag_m = diag + kinetic*m*m/(x*x-1)
        energies, eigen = eigh_tridiagonal(diag_m, off, select='v',
                                            select_range=(e0[0]-1e-9, e0[0]+energy_window))
        source = np.sqrt(2)*rho**m*ground
        weight = np.linalg.norm(eigen.T @ source)**2
        cutoff_weight += weight
        if m == 1:
            first_weight = weight
        action = (diag_m-e0[0])*source
        action[1:] += off*source[:-1]
        action[:-1] += off*source[1:]
        moment = kinetic*m*m*prob @ ((1-rho**2)**2*rho**(2*m-2))
        assert abs(source @ action - moment) < 3.0*h
    min_next = np.min(kinetic*49/(x*x-1) + 2*coupling*(x-1))
    assert min_next-e0[0] > energy_window or energy_window < eigh_tridiagonal(
        diag+kinetic*49/(x*x-1), off, select='i', select_range=(0,0), eigvals_only=True)[0]-e0[0]
    assert cutoff_weight >= first_weight >= first_lower > 0
    return cutoff_weight, first_lower, prob @ (x-1)


if __name__ == '__main__':
    rotation_check()
    network()
    old = np.array(sector_ground(3000, 3.0))
    refined = np.array(sector_ground(6000, 3.0))
    np.testing.assert_allclose(old, refined, atol=1e-3)
    print('weight below energy 3, charge-one lower bound, total norm', *refined)
