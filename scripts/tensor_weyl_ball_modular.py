"""Read a Fermi sea's digital-ball modular response directly from its correlations."""

from itertools import product

import numpy as np
from scipy.linalg import eigh, eigvalsh
from scipy.special import spherical_jn


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def vacuum_symbol_fourier(length):
    periodic = 2*np.pi*np.arange(length)/length
    qx = np.sin(periodic+np.pi/length)[:, None, None]
    qy = np.sin(periodic)[None, :, None]
    qz = np.sin(periodic)[None, None, :]
    energy = np.sqrt(qx**2+qy**2+qz**2)
    return np.stack([np.fft.ifftn(component/energy) for component in (qx, qy, qz)])


def correlation_and_sites(radius, fourier):
    length = fourier.shape[1]
    extent = int(np.ceil(radius))
    sites = np.array([x for x in product(range(-extent, extent+1), repeat=3)
                      if np.dot(x, x) <= radius**2])
    displacements = sites[:, None, :]-sites[None, :, :]
    i, j, k = (displacements % length).transpose(2, 0, 1)
    twist = np.exp(1j*np.pi/length*displacements[:, :, 0])
    spin_term = np.einsum('axy,ast->xsyt', fourier[:, i, j, k]*twist, PAULI)
    entries = 2*len(sites)
    correlation = (np.eye(entries)-spin_term.reshape(entries, entries))/2
    return correlation, sites


def gaussian_entropy(values):
    return -np.sum(values*np.log(values)+(1-values)*np.log1p(-values))


def modular_readout(radius, fourier, verify_entropy=False, compare_profiles=False):
    correlation, sites = correlation_and_sites(radius, fourier)
    length = fourier.shape[1]
    p = np.pi/length
    values, basis = eigh(correlation, driver='evd')
    assert min(values.min(), 1-values.max()) > 1e-13
    modular_levels = np.log1p(-values)-np.log(values)
    phase = np.exp(1j*p*sites[:, 0])
    particle = np.kron(phase, [1., 1.])/np.sqrt(2)
    hole = np.kron(phase, [1., -1.])/np.sqrt(2)
    plus_mode = basis.conj().T @ particle
    minus_mode = basis.conj().T @ hole
    weights = abs(plus_mode)**2-abs(minus_mode)**2
    # Both modular and physical energy expressions omit the same L^(-3).
    modular_energy = np.dot(modular_levels, weights)
    physical_energy = 2*np.sin(p)*len(sites)
    if verify_entropy:
        d_covariance = (np.outer(particle, particle.conj())-
                        np.outer(hole, hole.conj()))/length**3
        step = .01
        # A one-sided Gaussian change in the two momentum occupations.
        entropies = [gaussian_entropy(eigvalsh(correlation+t*d_covariance))
                     for t in (0., step, 2*step)]
        slope = (-3*entropies[0]+4*entropies[1]-entropies[2])/(2*step)
        np.testing.assert_allclose(slope*length**3, modular_energy, rtol=2e-6)
    volume_radius = (3*len(sites)/(4*np.pi))**(1/3)
    average_weight = modular_energy/physical_energy
    if compare_profiles:
        for harmonic in (1, 3, 5):
            q = (2*harmonic+1)*p
            wave = np.exp(1j*q*sites[:, 0])
            q_plus = basis.conj().T @ (np.kron(wave, [1., 1.])/np.sqrt(2))
            q_minus = basis.conj().T @ (np.kron(wave, [1., -1.])/np.sqrt(2))
            cross = (plus_mode.conj()*q_plus-minus_mode.conj()*q_minus).real
            modulated = np.dot(modular_levels, cross)/(np.sin(p)+np.sin(q))
            response = modulated/(modular_energy/(2*np.sin(p)))
            z = (q-p)*volume_radius
            conformal = 15*spherical_jn(2, z)/z**2
            flat_weight = 3*spherical_jn(1, z)/z
            print(f'cosine harmonic {harmonic}, response {response:.7f}, '
                  f'conformal {conformal:.7f}, flat weight {flat_weight:.7f}')
            assert abs(response-conformal) < abs(response-flat_weight)
    return len(sites), average_weight, average_weight/(2*np.pi*volume_radius/5)


if __name__ == '__main__':
    symbol = vacuum_symbol_fourier(64)
    for radius in (2., 4., 5., 5.5, 6.):
        count, weight, ratio = modular_readout(radius, symbol, verify_entropy=radius == 4.,
                                               compare_profiles=radius == 6.)
        print(f'radius {radius:g}, {count} sites, energy weight {weight:.7f}, '
              f'ratio to conformal ball {ratio:.7f}')
        if radius >= 5:
            assert abs(ratio-1) < .03
    # A second box changes both the vacuum boundary correction and input energy.
    _, _, ratio_48 = modular_readout(5, vacuum_symbol_fourier(48))
    _, _, ratio_64 = modular_readout(5, symbol)
    assert abs(ratio_48-ratio_64) < .002
    print(f'radius-5 ratio at side 48 vs 64: {ratio_48:.7f}, {ratio_64:.7f}')
