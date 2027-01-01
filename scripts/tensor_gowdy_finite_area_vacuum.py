"""Area force and the two endpoint clock allocations in the hyperbolic shear pair."""

import numpy as np
from scipy.linalg import eigh_tridiagonal
from tensor_quantum_hyperbolic_shears import radial_ground


def radial_band(eta, eflat, count=120, parity=0):
    n = parity + 2*np.arange(count)
    diag_k = (n*n+n+1)/2
    off_k = -(n[:-1]+1)*(n[:-1]+2)/4
    diagonal = (2*n+1)*eflat + eta*diag_k
    energy, basis = eigh_tridiagonal(diagonal, eta*off_k, select='i', select_range=(0, 0))
    state = basis[:, 0]
    force = np.dot(diag_k, state**2) + 2*np.dot(off_k, state[:-1]*state[1:])
    return energy[0], force


def independent_shape_grid(D, J, T, contrast):
    # This uses the original x=cosh(d) metric, prior to the T-dependent dilation.
    points, zmax = 11000, 55
    energies, coord, f, _ = radial_ground(D/(2*T), J*T, points, 1+zmax/T)
    dx = coord[1]-coord[0]
    var = np.sum((coord-1)**2*f**2)*dx - (np.sum((coord-1)*f**2)*dx)**2
    predicted = (J*T*np.sinh(contrast))**2*var
    faces = coord[0]-dx/2 + dx*np.arange(points+1)
    faces[0] = 1.
    conductance = (D/T)*(faces*faces-1)/dx**2
    diag = conductance[:-1]+conductance[1:]
    diag[-1] += conductance[-1]
    kinetic = diag*f
    kinetic[1:] -= conductance[1:-1]*f[:-1]
    kinetic[:-1] -= conductance[1:-1]*f[1:]
    bond = J*T*(coord-1)*f
    def site(orientation, crossed):
        spring = np.exp((-1 if crossed else 1)*orientation*contrast)
        return (np.exp(-orientation*contrast)*kinetic + spring*bond)/2
    h1, h2 = site(1, False), site(-1, False)
    norm = lambda v: np.sqrt(dx*np.dot(v, v))
    def variance(v):
        return norm(v - dx*np.dot(f, v)*f)**2
    np.testing.assert_allclose(norm(h1+h2-np.cosh(contrast)*energies[0]*f), 0, atol=2e-7)
    np.testing.assert_allclose(variance(h1), predicted, rtol=3e-7)
    np.testing.assert_allclose(variance(h2), predicted, rtol=3e-7)
    assert max(variance(site(1, True)), variance(site(-1, True))) < 1e-13
    return energies, predicted


def main():
    D, J, contrast = 0.8, 1.25, 0.7
    eflat = np.sqrt(2*D*J)
    for T in (0.4, 1., 6., 40.):
        eta = D/T
        e0, slope = radial_band(eta, eflat)
        e1, _ = radial_band(eta, eflat, parity=1)
        finite, var = independent_shape_grid(D, J, T, contrast)
        np.testing.assert_allclose([e0, e1], finite, rtol=4e-5)
        delta = T*2e-4
        force = (radial_band(D/(T-delta), eflat)[0]-radial_band(D/(T+delta), eflat)[0])/(2*delta)
        np.testing.assert_allclose(force*T*T/D, slope, rtol=4e-6)
        assert 0.25 < slope < 0.5 and eflat+eta/4 < e0 < eflat+eta/2
        print(f'area {T:4g} scaled force {slope:.8f}, direct-port variance {var:.9f}')
    T = 500
    eta = D/T
    e0, slope = radial_band(eta, eflat, count=20)
    e1, _ = radial_band(eta, eflat, count=20, parity=1)
    np.testing.assert_allclose((e0-eflat-eta/2)/eta**2, -1/(16*eflat), rtol=0.003)
    np.testing.assert_allclose((e1-e0-2*eflat)/eta, 1, rtol=0.002)
    _, var = independent_shape_grid(D, J, T, contrast)
    np.testing.assert_allclose(var, D*J*np.sinh(contrast)**2/2, rtol=0.004)
    print('large-area gap slope, variance asymptote ratios',
          (e1-e0-2*eflat)/eta, var/(D*J*np.sinh(contrast)**2/2))


if __name__ == '__main__':
    main()
