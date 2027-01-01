"""A local signed-frequency implementation on a nonstatic stationary metric."""
from itertools import combinations

import numpy as np
from scipy.linalg import block_diag, eigvalsh, lu_factor, solve

from tensor_static_proca_clock_ports import cell, local_power

SIGNS = np.array([-1, 3, -3, 1])


def stationary_cell():
    d, curl, rate, densities = cell(3)
    maps = [local_power(g, .5) for g in densities]
    d = maps[1] @ solve(maps[0].T, d.T).T
    curl = maps[2] @ solve(maps[1].T, curl.T).T
    np.testing.assert_allclose(curl @ d, 0, atol=3e-14)
    phase = 2 * np.pi * np.arange(len(rate)) / len(rate)
    beta = np.column_stack([.19 * np.cos(phase), .28 * np.sin(phase), .13 * np.cos(2*phase)])
    i1 = block_diag(*beta[:, None, :])
    terms = []
    for b in beta:
        mat = np.zeros((3, 3))
        for z, (i, j) in enumerate(combinations(range(3), 2)):
            mat[j, z], mat[i, z] = b[i], -b[j]
        terms.append(mat)
    i2 = block_diag(*terms)
    return d, curl, np.diag(rate), np.diag(np.repeat(rate, 3)), i1, i2


def positive_root(matrix):
    values, vectors = np.linalg.eigh(matrix)
    assert min(values) > 0
    return (vectors * np.sqrt(values)) @ vectors.T


def factors(data, mass, vector):
    d, curl, n0, n1, i1, i2 = data
    n, derivative, contraction, next_n = (n1, curl, i2, n1) if vector else (n0, d, i1, n1)
    root_n = np.sqrt(n)
    cross = solve(root_n, contraction @ derivative)
    hodge_mass = n - i1.T @ solve(n0, i1) if vector else n
    top = np.block([[mass*positive_root(hodge_mass), np.zeros_like(n)], [cross, root_n]])
    residual = positive_root(next_n - contraction.T @ solve(n, contraction)) @ derivative
    rest = np.hstack([residual, np.zeros_like(residual)])
    if vector:
        rest = np.vstack([rest, np.hstack([mass*solve(np.sqrt(n0), i1), np.sqrt(n0) @ d.T / mass])])
    L = np.vstack([top, rest])
    J = np.block([[np.zeros_like(n), np.eye(len(n))], [-np.eye(len(n)), np.zeros_like(n)]])
    guard = np.hstack([-solve(top.T, rest.T).T, np.eye(len(rest))])
    np.testing.assert_allclose(guard @ L, 0, atol=4e-14)
    physical = L.T @ L
    clock_shift = contraction @ derivative + (d @ i1 if vector else 0)
    K = n + (d @ n0 @ d.T / mass**2 if vector else 0)
    V = mass**2*n + derivative.T @ next_n @ derivative
    np.testing.assert_allclose(physical, np.block([[V, clock_shift.T], [clock_shift, K]]), atol=5e-14)
    spectrum = eigvalsh(1j * L @ J @ L.T + .47 * guard.T @ guard)
    negative = -spectrum[spectrum < -1e-10][::-1]
    root = positive_root(physical)
    physical_freq = eigvalsh(1j * root @ J @ root)[len(n):]
    np.testing.assert_allclose(negative, physical_freq, atol=2e-13)
    assert np.min(spectrum[spectrum > 1e-10]) >= min(.47, physical_freq.min()) - 2e-13
    return physical_freq


def covariant_fiber(data, omega):
    d, curl, n0, n1, i1, i2 = data
    a, b = len(n0), len(n1)
    def metric(temporal, spatial, shift):
        # Continue b_E to -i beta after forming the real Euclidean Gram matrix.
        inverse = np.diag(1 / np.diag(temporal))
        shift = -1j * shift
        return np.block([[inverse, -inverse @ shift], [-shift.T @ inverse, spatial+shift.T @ inverse @ shift]])
    g1 = metric(n0, n1, i1)
    g2 = metric(n1, n1, i2)
    exterior0 = np.vstack([1j*omega*np.eye(a), d])
    exterior1 = np.block([[-d, 1j*omega*np.eye(b)], [np.zeros((b, a)), curl]])
    adj0 = solve(n0, exterior0.conj().T @ g1)
    adj1 = solve(g1, exterior1.conj().T @ g2)
    return adj0 @ exterior0, exterior0 @ adj0 + adj1 @ exterior1


def main():
    data = stationary_cell()
    masses2 = .8**2 * np.arange(1, 5)
    frequencies = [[factors(data, np.sqrt(mu), species) for species in (False, True)] for mu in masses2]
    energy = .5 * sum(c * (w1.sum() - 3*w0.sum()) for c, (w0, w1) in zip(SIGNS, frequencies))
    worst = 0.
    for omega in (0., .19, 1.17, 4.1):
        d0, d1 = covariant_fiber(data, omega)
        difference = []
        for mu, (w0, w1) in zip(masses2, frequencies):
            def logdet(L):
                lu, piv = lu_factor(L + mu*np.eye(len(L)))
                diagonal = lu.diagonal()
                assert np.all(np.abs(diagonal) > 0)
                phase = (-1)**np.count_nonzero(piv != np.arange(len(piv))) * np.prod(diagonal/np.abs(diagonal))
                value = np.log(np.abs(diagonal)).sum()
                np.testing.assert_allclose(phase, 1, atol=3e-12)
                return value
            canonical = np.log(omega**2+w1**2).sum() - 3*np.log(omega**2+w0**2).sum()
            difference.append(logdet(d1) - 4*logdet(d0) - canonical)
        worst = max(worst, abs(SIGNS @ difference), np.ptp(difference))
    assert worst < 5e-11
    print(f"Complete signed stationary vacuum {energy:+.10f}; worst determinant discrepancy {worst:.3g}")


if __name__ == '__main__':
    main()
