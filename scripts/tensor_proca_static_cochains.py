"""Compare covariant and canonical Proca determinants on a static cochain torus."""

from itertools import product

import numpy as np
from scipy.linalg import block_diag, cholesky, eigvals, eigvalsh, solve_triangular


def torus(shape):
    sites = list(product(*(range(n) for n in shape)))
    size = len(sites)
    partial = []
    for i, n in enumerate(shape):
        forward = -np.eye(size)
        for row, site in enumerate(sites):
            following = list(site)
            following[i] = (following[i] + 1) % n
            forward[row, sites.index(tuple(following))] += 1
        partial.append(forward)
    dx, dy, dz = partial
    zero = np.zeros_like(dx)
    curl = np.block([[zero, -dz, dy], [dz, zero, -dx], [-dy, dx, zero]])
    return sites, np.vstack(partial), curl


def weighted_tensor(blocks):
    return np.block([[np.diag(blocks[:, i, j]) for j in range(3)] for i in range(3)])


def orthonormal_map(matrix, source, target):
    c_src, c_tgt = cholesky(source), cholesky(target)
    return c_tgt @ matrix @ solve_triangular(c_src, np.eye(len(source)))


def main():
    sites, grad, curl = torus((3, 2, 2))
    n0, n1 = len(sites), len(grad)
    i0, i1 = np.eye(n0), np.eye(n1)
    angles = 2 * np.pi * np.arange(n0) / n0
    lapse = 1.45 + 0.29 * np.cos(angles) + 0.17 * np.sin(2 * angles)
    q = []
    for a in angles:
        triad = np.array([[1 + 0.2 * np.sin(a), 0, 0],
                          [0.17 * np.cos(a), 1.1 + 0.13 * np.cos(2*a), 0],
                          [0.11 * np.sin(3*a), -0.21, 1.2]])
        q.append(triad @ triad.T)
    q = np.asarray(q)
    volume = np.sqrt(np.linalg.det(q))
    scalar = np.diag(volume * lapse)
    temporal = np.diag(volume / lapse)
    electric = weighted_tensor(np.linalg.inv(q) * (volume / lapse)[:, None, None])
    spatial = weighted_tensor(np.linalg.inv(q) * (volume * lapse)[:, None, None])
    magnetic = weighted_tensor(q * (lapse / volume)[:, None, None])
    covariant1 = block_diag(temporal, spatial)
    covariant2 = block_diag(electric, magnetic)
    contact = np.linalg.slogdet(electric)[1] - np.linalg.slogdet(spatial)[1]
    np.testing.assert_allclose(contact, -6 * np.log(lapse).sum())
    assert abs(contact) > 1 and not np.any(curl @ grad)

    masses2 = 0.7 * np.arange(1, 5)
    weights = np.array([-1, 3, -3, 1])
    frequencies = []
    worst_symplectic = 0.
    for m2 in masses2:
        kinetic = np.linalg.inv(electric) + grad @ np.linalg.solve(temporal, grad.T) / m2
        potential = curl.T @ magnetic @ curl + m2 * spatial
        nu2 = eigvalsh(potential, np.linalg.inv(kinetic))
        generator = np.block([[0*i1, kinetic], [-potential, 0*i1]])
        phase_eigenvalues = eigvals(generator)
        normal = np.sort(phase_eigenvalues.imag[phase_eigenvalues.imag > 0])**2
        worst_symplectic = max(worst_symplectic, np.max(abs(normal - nu2)), np.max(abs(phase_eigenvalues.real)))
        frequencies.append(nu2)
    frequencies = np.array(frequencies)
    worst_unfiltered = worst_filtered = 0.
    for omega in (0., 0.03, 0.8, 2.52, 11.1):
        d0 = np.vstack((1j * omega * i0, grad))
        d1 = np.block([[-grad, 1j * omega * i1], [np.zeros((len(curl), n0)), curl]])
        assert np.linalg.norm(d1 @ d0) < 1e-13
        d0_orth = orthonormal_map(d0, scalar, covariant1)
        d1_orth = orthonormal_map(d1, covariant1, covariant2)
        spectrum0 = eigvalsh(d0_orth.conj().T @ d0_orth)
        spectrum1 = eigvalsh(d0_orth @ d0_orth.conj().T + d1_orth.conj().T @ d1_orth)
        if omega == 0:
            assert np.count_nonzero(abs(spectrum0) < 1e-10) == 1
            assert np.count_nonzero(abs(spectrum1) < 1e-10) == 4
        covariant = np.log(spectrum1 + masses2[:, None]).sum(1) - np.log(spectrum0 + masses2[:, None]).sum(1)
        canonical = np.log(frequencies + omega**2).sum(1)
        worst_unfiltered = max(worst_unfiltered, np.max(abs(covariant - canonical - contact)))
        worst_filtered = max(worst_filtered, abs(weights @ (covariant - canonical)))
    assert worst_unfiltered < 3e-12 and worst_filtered < 1e-11 and worst_symplectic < 1e-10
    print(f'log measure contact {contact:.10f}, Proca per-mass discrepancy {worst_unfiltered:.3g}')
    print(f'filtered log discrepancy {worst_filtered:.3g}, canonical symplectic spectrum error {worst_symplectic:.3g}')


if __name__ == '__main__':
    main()
